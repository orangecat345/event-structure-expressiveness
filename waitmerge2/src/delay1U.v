// Behavioral test double for compiling the public replacements.
// No timing information from a cell library.
`timescale 1ns/1ps
module delay1U(input inR, output outR, input rst);
  wire delayed;
  assign #1 delayed = inR;
  assign outR = rst & delayed;
endmodule
