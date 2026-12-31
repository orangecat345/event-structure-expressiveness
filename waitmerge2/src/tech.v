`timescale 1ns/1ps
// SMIC28 implementation of the two library-specific wrappers from the snapshot.
module contTap(input trig, output req, input rst);
 wire qb;
 INV2_140P9T35R inv6(.I(req),.ZN(qb));
 DRNQV2_140P9T35R ffState(.D(qb),.CK(trig),.RDN(rst),.Q(req));
endmodule
module delay1U(input inR, output outR, input rst);
 wire a;
 DEL1V4_140P9T35R d(.I(inR),.Z(a));
 CLKAND2V3_140P9T35R g(.A1(a),.A2(rst),.Z(outR));
endmodule
