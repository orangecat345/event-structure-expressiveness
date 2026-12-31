// Event-level test doubles. No claim about a foundry pulse width.
`timescale 1ns/1ps
module INVM0HM(input A,output Z); assign Z=~A; endmodule
module DEL1M1HM(input A,output Z); assign #1 Z=A; endmodule
module DEL1M4HM(input A,output Z); assign #1 Z=A; endmodule
module AN2M0HM(input A,B,output Z); assign Z=A&B; endmodule
module XOR2M0HM(input A,B,output Z); assign Z=A^B; endmodule
module XNR2M0HM(input A,B,output Z); assign Z=~(A^B); endmodule
module BUFM2HM(input A,output Z); assign Z=A; endmodule
module DFQRM2HM(input D,CK,RB,output reg Q);
 always @(posedge CK or negedge RB) if(!RB) Q<=0; else Q<=D;
endmodule
module DRNQV2_140P9T35R(input D,CK,RDN,output reg Q);
 always @(posedge CK or negedge RDN) if(!RDN) Q<=0; else Q<=D;
endmodule
module BUFV8_140P9T35R(input I,output Z); assign Z=I; endmodule
module LAHRNQV2_140P9T35R(input D,E,RDN,output reg Q);
 always @(*) if(!RDN) Q<=0; else if(E) Q<=D;
endmodule
