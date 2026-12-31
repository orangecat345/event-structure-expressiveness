   end else if($test$plusargs("match1") || $test$plusargs("width1") ||
       $test$plusargs("data1") || $test$plusargs("joint1") || $test$plusargs("focus1")) begin : match_profile
     integer a0, a1, shift1, p0, xlate, cj;
     a0=292; a1=292; shift1=0; p0=200; xlate=0; cj=0;
     if($test$plusargs("profile=ssg_v0p81_-40c")) cj=0;
     if($test$plusargs("profile=ssg_v0p81_125c")) cj=1;
     if($test$plusargs("profile=ffg_v0p99_-40c")) cj=2;
     if($test$plusargs("profile=ffg_v0p99_125c")) cj=3;
     case (cj)
       0: case(ID)
         0: begin a0=292; a1=292; shift1=0; p0=132; xlate=559; end
         1: begin a0=292; a1=292; shift1=0; p0=76; xlate=565; end
         2: begin a0=292; a1=292; shift1=0; p0=128; xlate=921; end
         3: begin a0=292; a1=292; shift1=0; p0=181; xlate=168; end
         6: begin a0=292; a1=292; shift1=0; p0=128; xlate=107; end
         12: begin a0=292; a1=292; shift1=0; p0=128; xlate=183; end
         13: begin a0=292; a1=292; shift1=0; p0=128; xlate=183; end
         16: begin a0=292; a1=292; shift1=0; p0=128; xlate=701; end
         default: begin end
       endcase
       1: case(ID)
         0: begin a0=233; a1=233; shift1=0; p0=114; xlate=458; end
         1: begin a0=233; a1=233; shift1=0; p0=55; xlate=468; end
         2: begin a0=234; a1=234; shift1=0; p0=121; xlate=748; end
         3: begin a0=233; a1=234; shift1=-1; p0=142; xlate=141; end
         6: begin a0=233; a1=233; shift1=0; p0=121; xlate=90; end
         12: begin a0=234; a1=234; shift1=0; p0=121; xlate=149; end
         13: begin a0=234; a1=234; shift1=0; p0=121; xlate=149; end
         16: begin a0=234; a1=234; shift1=0; p0=121; xlate=569; end
         default: begin end
       endcase
       2: case(ID)
         0: begin a0=122; a1=122; shift1=0; p0=64; xlate=239; end
         1: begin a0=122; a1=122; shift1=0; p0=50; xlate=240; end
         2: begin a0=122; a1=122; shift1=0; p0=121; xlate=382; end
         3: begin a0=122; a1=122; shift1=0; p0=121; xlate=71; end
         6: begin a0=122; a1=122; shift1=0; p0=121; xlate=45; end
         12: begin a0=122; a1=122; shift1=0; p0=121; xlate=74; end
         13: begin a0=122; a1=122; shift1=0; p0=121; xlate=74; end
         16: begin a0=122; a1=122; shift1=0; p0=121; xlate=294; end
         default: begin end
       endcase
       3: case(ID)
         0: begin a0=121; a1=121; shift1=0; p0=69; xlate=241; end
         1: begin a0=121; a1=121; shift1=0; p0=50; xlate=243; end
         2: begin a0=120; a1=120; shift1=0; p0=121; xlate=384; end
         3: begin a0=121; a1=121; shift1=0; p0=121; xlate=73; end
         6: begin a0=121; a1=121; shift1=0; p0=121; xlate=45; end
         12: begin a0=120; a1=120; shift1=0; p0=121; xlate=73; end
         13: begin a0=120; a1=120; shift1=0; p0=121; xlate=73; end
         16: begin a0=120; a1=120; shift1=0; p0=121; xlate=293; end
         default: begin end
       endcase
     endcase
     for(j=-750;j<=750;j=j+1) begin
       if($test$plusargs("focus1")) begin
         tx(7,j+shift1,a0,a1,0,0,1);
         tx(6,j,p0,p0,(j<0 ? -j : j)+xlate,1,0);
       end else begin
         for(i=0;i<4;i=i+1) begin
           if($test$plusargs("match1")) tx(7,j+shift1,a0,a1,0,i[0],i[1]);
           else if($test$plusargs("width1")) tx(7,j,p0,p0,0,i[0],i[1]);
           else if($test$plusargs("data1")) tx(6,j,2000,2000,(j<0 ? -j : j)+xlate,i[0],i[1]);
           else tx(6,j,p0,p0,(j<0 ? -j : j)+xlate,i[0],i[1]);
         end
       end
     end
