# What can a guarded event model express?

**[MIT + NO CLAUDE License (MITNC-1.0)](LICENSE)** · `LicenseRef-MITNC-1.0` · [Upstream template](https://github.com/the-shop/mitnc/blob/c60939f0d38bcd3368c16680de33d2cf96adb87a/LICENSE)

This license covers the project's original papers, proofs, code, documentation and research data. Section 2 excludes Anthropic and the other parties it defines, including specified uses for training and evaluation. Independent users may choose their tools under Section 2(c). Redistributors must preserve the notices and exclusion. Third-party material remains subject to its own terms.

[中文说明](README.zh-CN.md) · [Paper (PDF)](expressiveness.pdf) · [LaTeX](paper/main.tex) · [Model review](SURVEY.md) · [Lean 4](lean/) · [Finite checks](checks/)

A research draft with reproducible proofs and finite experiments. No arXiv submission or peer review is claimed.

**[IEEE conference layout](paper/ieee/README.md)** · [All two-column PDFs, TeX sources and license in a ZIP](paper/ieee/event-structures-ieee.zip). The table below links to the reading editions.

## Revised textbook and new results

[《分析事件结构》 · Chinese textbook, 320 pages](records/第九阶段/宽度三与循环记录/校订本/output/pdf/分析事件结构.pdf) · [Interactive book and worksheets (ZIP)](https://github.com/orangecat345/event-structure-expressiveness/raw/refs/heads/main/records/downloads/analysis-of-event-structures.zip) · [Research guide](records/README.md#english-guide) · [18 replay suites (ZIP)](https://github.com/orangecat345/event-structure-expressiveness/raw/refs/heads/main/records/downloads/research-replay.zip)

Do three concurrent controllers have to remember how their actions interleaved? For the [cyclic permission contract](records/第九阶段/宽度三与循环记录/README.md), allow at most three codes at any one cut. The exact minimum is **130,832** reachable codes. Requiring a common code for all interleavings of fixed local histories raises the minimum to **135,200**. Only the first fits in 17 bits. The distinction depends on the width cap.

[Five-copy exact cost](records/第九阶段/宽度三与循环记录/单起点/五份恰好243码.md) · [Six-input join and data storage](records/第九阶段/宽度三与循环记录/合流计数/逐位/三路上限/带数据/README.md) · [WaitMerge from exported GES to RTL](waitmerge2/README.md) · [Public archive notes](records/PROVENANCE.md)

## Finite controller experiments

[Optimal controllers with exponentially different record widths](controllers/optimal.md#english-summary) · [When can a checker merge histories?](controllers/design.md#summary) · [Lean certificate theorem](controllers/ControllerAudit.lean) · [Concurrent control and memory](controllers/README.md) · [32 replay suites](controllers/第九阶段/事件结构谱分类/合成算术上同调/总复核.md). One cyclic permission contract costs 50 codes with history or 52 with one code per cut. At three copies the minimum same-cut width under 17 bits is three. The public replay checks two exported finite tables in place of the local compiler and interpreter.

## Research articles

| Question | Main result | Article |
|---|---|---|
| I. What must a guarded event system remember? | A configuration-aware update gives a chromatic one-shot cost and a fractional asymptotic rate, even when the joint graph loses edges. | [PDF](paper/memory.pdf) · [Source](paper/memory.tex) |
| II. When must a controller remember event order? | We prove stability near minimum storage, the three-copy width curve and exact strict costs for mixtures through four factors. | [PDF](paper/records.pdf) · [Source](paper/records.tex) |
| III. Single-start and multi-start memory rates | We give strict gaps, initial information thresholds, the exact curve under local updates and all two-copy costs for mixtures of $X,Y$. | [PDF](paper/spectrum.pdf) · [Source](paper/spectrum.tex) |
| IV. Testing memory spectra with prime event structures | A family of independent single-start tests recovers a common lower endpoint. A seven-edge choice tree witnesses a gap. | [PDF](paper/contexts.pdf) · [Source](paper/contexts.tex) |
| V. How many starts must survive? | Two independent tests give different limits even on a depth-three prime structure. A grouped test measures the least ordinary price with a near-linear number of events. | [PDF](paper/surplus.pdf) · [Source](paper/surplus.tex) |
| VI. The price of a read link in a concurrent controller | All retained prices of a prime family follow from minimax covers. Every strict spectral point gives the exact bit budget. Two raw-flag menus have strict multiplicativity through five factors. | [PDF](paper/wires.pdf) · [Source](paper/wires.tex) |
| VII. When is a minimum memory rate first attained? | The same integer optimum $m+1$ is first achieved at $2m^2$ or at two surviving starts, depending on the write inputs. A twenty-event example separates 128 from two. | [PDF](paper/attainment.pdf) · [Source](paper/attainment.tex) |

The pentagon and the four-event system both exhibit a gap. For the four-event system the one-start rate now exceeds [**2.56309246**](records/第九阶段/宽度三与循环记录/恢复边界/README.md) and is at most 3. The entropy proofs are on paper. [Pentagon](spectrum/selector.md) · [Four-event proof](recovery/README.md) · [Rational certificate](recovery/certificate.py).

Run `python -B paper/check_series.py` with pdfLaTeX on PATH. Append `--exact` to require byte-identical output with the same fonts and compiler. Run `python -B spectrum/rate.py spectrum/pentagon.json` for the general rational estimate. The specialized predictor in Article III gives a stronger pentagon bound. Each article includes the repository licence.

## Follow-up studies

[Strict multiplicativity through five copies](contexts/cube.md). Every strict controller for a mixture of the two exposure families has an orientation on which all designated signals and markers can be recovered. The dimension bound uses 13 independently checked RUP refutations.

**[An exact representation by missing read links](contexts/wires.md)** For a fixed prime event structure, varying a single family of update views realizes minimax bipartite vertex covers. All retained costs are exact. [Every strict spectral point recovers the one-copy bit budget](contexts/wire_prices.md) by rounding its logarithm up. [Estimator](contexts/wires.py) · [Lean lower bound](contexts/Wires.lean).

[The price of a read bit](contexts/exposure.md). Two finite prime families have strict cost $2^{1+d}$ and width-two cost 2 when the smaller hidden side has $d$ bits. [Parallel copies and spectra](contexts/exposure_order.md) give an exact minimum-budget order record, an entropy bound, and an ordering reversed by every strict spectral point over any prescribed bounded price interval.

**[One trigger tests a set of signals](contexts/pool.md)** At strict price $N$ the test needs $(\log N)^{2+o(1)}$ events and depth $\Theta(\log N)$. With width two only the parity of the selected set is needed at an active edge. The total cost then drops to three. [Replay](contexts/pool.py) · [Lean](contexts/Pool.lean).

**[Distinct bit positions at the two endpoints](contexts/opposite.md)** The prime tests now need only $(\log N)^{3+o(1)}$ events at depth $\Theta(\log N)$. The two ends share column names and may compare different signal positions. [Replay](contexts/opposite.py) · [Lean](contexts/Opposite.lean).

**[Polylogarithmic event count](contexts/parity.md)** At depth $O(\log N)$ an independent prime test of strict cost $N=2^p(s^2+1)$ measures the same $b(A)$ with $(\log N)^{4+o(1)}$ events. A two-code allowance per class reduces the total cost to three. [Replay](contexts/parity.py) · [Lean counting proof](contexts/Parity.lean).

**[Near-linear tests of the least point](contexts/bits.md)** Independent raw-flag prime tests measure $b(A)$ under a history recovery condition. With strict cost $N$, they use $N(\log N)^{3+o(1)}$ events and exactly three codes at every width $w\ge 2$. The logarithmic exponent is optimal within this binary construction. [Graph bounds](contexts/adapted.md) · [Replay](contexts/bits.py) · [Lean](contexts/Bits.lean) · [Earlier two-level design](contexts/layered.md).

**[Ten columns in a prime event structure](contexts/corners.md)** Orienting each pair separately lowers the raw-flag prime background exponent bound to $\log_2 10$. For one copy of $H$, the smallest numbers of columns saturating the single-choice volume are eight and ten in the three- and four-corner families, even with layer-dependent encodings. [Verifier](contexts/corners.py) · [Lean lemmas](contexts/Corners.lean).

**[Generating starts costs more than retaining them](contexts/empty.md)** On $H$, freely supplied starts need one bit per copy. Ordinary independent backgrounds require $\log_2 3\le\tau(H)\le3$. Even before the background acts, a near-optimal joint table must distinguish at least $6^{n-o(n)}$ codes. [Lean lemmas](contexts/Empty.lean) · [Two finite constructions](contexts/empty.py).

**[An exact one-bit threshold on three events](contexts/flip.md)** $b(H)=\iota(H)=2$, $M(H)=3$ and $\rho(H)>2.2518$. The optimal volume $2^nk$ is attainable exactly when $2^n\mid k$. Even asymptotic equality in the exponent requires one bit of retained start information per copy, which suffices. [Lean lemmas](contexts/Flip.lean) · [Two-copy refutation](contexts/flip.py).

**[All raw flag masks on three identities](contexts/two.md)** Extra starts cannot improve the cost of retaining two images in any of 9,703,424 marked contracts with these views. The small subproblems have rational dual certificates or independently checked RUP proofs. [Verifier](contexts/two.py) · [Compressed certificates](contexts/two.json.xz).

**[Every blind three-event system](contexts/blind.md)** Across 2,369 marked contracts, $M_k=I_k=\lceil kb\rceil$ for every $k$. Eleven values occur, with reduced denominators up to five. [Residual languages and the two limits](contexts/residual.md) · [Exact rational certificates](contexts/blind.json) · [Verifier](contexts/blind.py).

**[The exact cost of recording order](contexts/square.md)** For two copies of a sequential system, widths one and two both cost 25 codes. All widths from three onward cost 24. The only swaps are between copies. [Controller](contexts/loose24_3s.json) · [Replay](contexts/square_loose.py) · [Last four refutations](contexts/square_split.py).

**[The least ordinary spectral point on prime event structures](contexts/prime_grouped.md)** One sequence of prime tests with raw occurrence flags measures $b(A)$ on every prime system, including its static CSP and process-algebra presentations. [A 20-event example of depth three](contexts/prime_surplus.md) has $6=b<\iota=19/3<M=7$. [Product audit](contexts/prime_joint.py) · [Lean](contexts/PrimeGrouped.lean).

**[One family measuring the minimum](contexts/grouped.md)** For every tagged object $A$ the same ordinary contexts satisfy $M(AC_s)/(s^2+1)\to b(A)$. Hence $b$ is the least ordinary spectral point on the tagged library with these tests. [A sequential 15-event system](contexts/surplus.md) has $b=4<\iota=17/4$, with exact costs for every retained size. [Finite audit](contexts/grouped_finite.py) · [Lean](contexts/Grouped.lean).

**[Finite savings and growing backgrounds](contexts/compact.md)** A 16-column prime test gives 50 codes for $X$ or $Y$ instead of the separate product of 51. For $Z$ the 20-column test uses 83 versus 84. Raw-flag tests also attain the normalized minimum for mixed powers up to a ratio tending to one. [Table audit](contexts/compact.py) · [Lean](contexts/Compact.lean).

**[Spectrum tests in static CSP, process algebra and event structures](contexts/static.md)** [Prime structures of depth five](contexts/projection.md) suffice with raw occurrence projections and [polynomially many events](contexts/graphs.md). [Shortest sequential examples](contexts/minimum.md) separate the ordinary strict spectrum with seven events, or eight at depth two. The event minima concern trees with one distinct identity per edge and guards reading subsets of raw occurrence flags. [Lean](contexts/Projection.lean) · [Network audit](contexts/projection.py) · [Tree census](contexts/small_tree.py).

**[The lower endpoint using only ordinary one-start contexts](contexts/README.md)** A common family of five-step backgrounds recovers the normalized cost of preserving all starts. In any independent product library containing these tests, one ordinary strict spectral point simultaneously takes values $5/2,5/2,7/2$ on $X,Y,Z$ when present. A [background](contexts/device.md) with strict cost $N+1$ needs just three codes at width two. [Finite examples](contexts/tag.md) · [Lean](contexts/Context.lean) · [Checks](contexts/results.txt).

**[Mixed products with a synchronising component](lift/mixed.md)** For up to four factors the exact strict cost is $3^p4^q$ for $p$ copies of $X,Y$ combined and $q$ copies of $Z$. Preserving or dropping the two local squares of the synchronising components in $XYZZ$ costs 144 or 81 codes respectively. [Lean](lift/Mixed.lean) · [Independent checks](lift/mixed.txt).

**[Four copies cost exactly 81 codes](lift/README.md)** The result holds for arbitrary joint encoding of $X,Y$ mixtures under strict convergence. Two independent searches test a two-copy inequality on the 741 remaining axis pairs. [Five copies](records/第九阶段/宽度三与循环记录/单起点/五份恰好243码.md) require exactly 243 codes, closing the [earlier interval](lift/five.md). [Lean lemmas](lift/Lift.lean) · [Standard checks](lift/results.txt) · [Extended checks](lift/extended.txt).

**[Two systems with two surviving starts](recovery/pair.md)** Arbitrary joint codes require 15, 20 and 28 states for $XX,XZ,ZZ$. The [exact formula](recovery/residues.md) for any pair from $X,Y$ is $M_{4j+r}=25j+(0,9,15,21)_r$. [Saturation and parity](recovery/saturation.md) rule out the last missing cost, even with extra starts.

**[How many initial states must survive?](recovery/reserve.md)** Reaching a normalized cost of $5/2$ requires a retained information rate of at least $1/5$ bit per copy. With correlated starts and local updates the [exact curve](recovery/factor.md) reaches that cost at one bit. A [minimal 13-code example](recovery/patterns.md) rules out a direct count of all label patterns.

**[Strict separation via recovery](recovery/README.md)**. A random order of choosing witnesses resolves the open $5/2$ endpoint for the four-event example. A [general theorem](recovery/general.md) applies to mixtures with a synchronising CSP example and its event-structure and process-algebra presentations. [Sharper bounds](recovery/sharpen.md) · [Lean](recovery/Recovery.lean) · [Checks](recovery/results.txt).

**[Stability near minimum memory](stability/README.md)**. Even $n+o(n)$ bits force $n-o(n)$ bits of worst-case order distinction in the blind four-event example. The normalized log price has right derivative 1 at zero. [Finite constants](stability/one.md) · [Lean](stability/Stability.lean) · [Checks](stability/results.txt).

**[Exact order-record thresholds](width3/README.md)**. Three blind copies first reach widths 8, 4, 2 and 1 with 8, 12, 18 and 27 codes, respectively. The thresholds hold for every mixture of the four-event system and the marked three-event test. [Fresh proof replay](width3/proof.py) · [Independent checker](width3/rup.cpp) · [Lean](width3/Reach.lean).

**[Full abstraction under synchronous cost tests](testing/README.md)**. Independent backgrounds leave exponentially many connected posets indistinguishable. Synchronous tests recover the word language, marked squares and the price of joint observation requirements. One fresh event is necessary and sufficient for strict testing of blind interfaces. [Finite positive prices](testing/entropy.md) · [Lean](testing/Testing.lean) · [Evidence](testing/results.txt).

**[Representation across event structures, CSP and process algebra](translation/README.md)**. Exact tests for static synchronisation and nested interleaving preserve marked diamonds and the resource spectrum under matching observations. A [four-event extended bundle structure](translation/separation.md) separates ordinary strong bisimulation from strict convergence costs. Its multi-start cost is $\lceil 7k/2\rceil$. [Round trips](translation/roundtrip.py) · [Lean lemmas](translation/Translation.lean) · [Checks](translation/results.txt).

**[Optimal controllers](construction/README.md) and [event structures, CSP and process algebra](construction/models.md)**. The notes in Chinese give 24 exact Pareto frontiers, including a seven-bit optimum for unit transitions on the five-way routing protocol. A chain product theorem gives an exact asymptotic cost of $\sqrt{12}$ for a shared observation budget. The model comparison covers 1,000 three-event languages and distinguishes trace preservation from mandatory internal convergence. [Witness tables](construction/fronts.json) · [Lean lemmas](construction/Construction.lean) · [Checks](construction/results.txt).

**[A conditional bound for single-start systems](spectrum/slice-loss.md)** Injective endpoint maps on a recursive chain of slices imply a growth factor of at least $2.548$. Two verified examples show why injectivity needs proof.

**[A least spectral point for multi-start comparisons](spectrum/multi.md)** The four-event example admits a shared five-code table with two initial codes. [Exact certificates](spectrum/transport.json) match its normalized lower bound of $5/2$. The ordinary single-start growth rate remains open.

**[Resource estimation and the asymptotic spectrum](spectrum/SUMMARY.md)** A contextual cost preorder links storage, local observations and order recording. The [worked estimates](spectrum/estimates.md) include exact rational LP certificates and a ten-bit budget example.

**[When must a controller remember event order?](ORDER.md)** A four-event example forces a minimum-size controller to retain order. We prove an observation criterion for eliminating this record and check all 4,096 raw read masks. The notes also give a positive asymptotic storage cost under restricted updates.

**[When sharing helps](concurrency/branches.md)** A tagged extension admits a smaller shared code even with blind updates. For two copies with five cycle branches each, the exact budgets for widths 4, 2 and 1 are 319, 322 and 356.

[Representation theorem](representation/README.md) · [Chinese research notes](concurrency/README.md) · [Storage bounds and flag reads](concurrency/profile.md) · [Lean sensor proof](concurrency/Sensors.lean) · [Reproduction log](concurrency/results.txt)

Run `python -B verify_research.py` with Python 3.10+, Lean 4.34.1 and g++ with C++17 support. The original paper and its build instructions follow below.

## Main result

For a finite nonempty prefix-closed occurrence language without repeated identities, full context tables suffice exactly when histories with the same occurred set have the same possible future. A one-step comparison suffices. For a fixed positive-support history summary and a terminating law, conditional next-token rows, including stopping, must also agree. This is a claim about a closed observation contract, not preservation of all true-concurrency semantics.

A useful separation follows. An edge added and dropped by different modifiers can remember the order of those modifiers. Set-based contexts cannot. Conversely, all distinct words of length at most two over three events are realized by a context table. A singleton dynamic add/drop model that admits all pairs cannot enforce this capacity bound. See the paper for the exact edition and order convention. [Pinna](https://lmcs.episciences.org/6470/pdf) explicitly distinguishes the single-state restriction from [Arbach et al.](https://arxiv.org/abs/1801.02857).

## Reproduce

Use Lean 4.34.1 and its bundled Lake and Std, Python 3.10+ with no extra packages, and pdfLaTeX for typesetting. Run from the repository root.

~~~sh
cd lean
lake build
lake env lean Audit.lean
cd ..
python -B checks/census.py
python -B checks/verify.py
cd paper
pdflatex -halt-on-error main.tex
pdflatex -halt-on-error main.tex
~~~

The Lean audit covers 22 declarations. Compare its output with [axioms.txt](lean/axioms.txt). It should report at most propext, Classical.choice and Quot.sound. No external Lean library is needed. The paper's machine-checking section maps statements to formal declarations and identifies the limits of the formalization. In particular, the arithmetic tensor geometry theorem is an external input. Lean checks the finite decoder identity and a latent-support lower bound, not that external theorem.

## Reading the census

There are 1,000 possible prefix-closed one-shot languages containing the empty history on three named occurrences. We enumerate languages rather than count syntax trees. Dead occurrences are permitted. The observed singleton-language counts are BES 60, DES 63, SES 63, EBES 182, growing 355, ordered dynamic 502 and CDES 560. [Full difference matrix](checks/census.json). Ordered dynamic has 99 languages outside the context class. The reverse difference has size 157. These are finite cardinalities, not a global ranking.

[Quantitative examples](checks/results.json) use exact fractions. They include synthetic timeout laws, rational deadline tests, waiting-time matrices and distributed joint records. They are independent of physical circuit measurements.

This repository contains no compiled Lean object cache. The pinned sources and audit permit rebuilding in a fresh checkout. The review is organized by mathematical definition and explicitly flags changes of observation. It is not a claim to cover every publication or a mechanization of all surveyed models.
