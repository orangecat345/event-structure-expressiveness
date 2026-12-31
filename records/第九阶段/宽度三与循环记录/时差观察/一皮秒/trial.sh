#!/bin/bash
set -euo pipefail
export LC_ALL=C
umask 077
std="$BD_EDA_STD_VERILOG"
test -s "$std"
which vcs
date -u
# All checks are against named inputs from one old run.
sha256sum -c snapshot.sha256 >snapshot.rpt
sha256sum -c sent.sha256 >sent.rpt
test -s mapped.v
case "$(cat kind)" in
   pin) Jobs="late1 pulse1 gap1 focus1" ;;
   fifo) Jobs="skew1 focus1" ;;
   *) exit 10;;
esac
function simulations() {
  local j arg em=0
  ./simv +nominal +wave +sdfverbose >nominal.log 2>&1 || em=$?
  test -s wave.vcd
  mv wave.vcd nominal.vcd
  grep '^TOTAL,0,' nominal.log
  test "$(grep -c '^TOTAL,' nominal.log)" == "$(cat ../ncolumns)"
  if [ "$(basename "$PWD")" = rtl ]; then
    test "$em" = 0
    grep -q BENCH_DONE nominal.log
    if grep '^TOTAL,' nominal.log | grep -vq ',0$'; then exit 12; fi
  fi
  echo "nominal exit $em" >exits.rpt
  for j in $Jobs; do
    arg=""
    if [ "$j" = focus1 ]; then arg="+wave"; fi
    ./simv "+$j" +sdfverbose $arg >"$j.log" 2>&1
    grep -q BENCH_DONE "$j.log"
    test "$(grep -c '^TOTAL,' "$j.log")" == "$(cat ../ncolumns)"
    grep '^TOTAL,0,' "$j.log"
    echo "$j exit 0" >>exits.rpt
    if [ "$j" = focus1 ]; then test -s wave.vcd; fi
  done
  sha256sum -- *.log *.vcd exits.rpt >results.sha256
}
mkdir rtl
cp $(cat rtl.f) rtl.f rtl/
(
  cd rtl
  vcs -full64 -sverilog -timescale=1ns/1ps -debug_access+r -f rtl.f -top bench -o simv >compile.log 2>&1
  simulations
)
echo RTL_WAVEFORM_READY
for CORNER in ssg_v0p81_-40c ffg_v0p99_125c ffg_v0p99_-40c ssg_v0p81_125c; do
(
  echo "$CORNER"
  cd "$CORNER"
  test -s corner.sdf
  grep -Fq "$CORNER""_ccs" corner.sdf
  mode=max
  [[ $CORNER == ffg* ]] && mode=min
  vcs -full64 -sverilog -timescale=1ns/1ps +neg_tchk -negdelay -debug_access+r +sdfverbose \
    -sdf "$mode:bench.dut:corner.sdf" ../driver.sv ../top.sv ../mapped.v "$std" -top bench -o simv >annotate.log 2>&1
  simulations
  test -s sdfAnnotateInfo
  grep 'Annotated instances' sdfAnnotateInfo
)
done
date -u
echo DENSE_READY
