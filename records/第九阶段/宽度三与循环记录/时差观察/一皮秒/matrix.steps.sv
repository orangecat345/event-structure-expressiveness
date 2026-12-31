   end else if($test$plusargs("grid1") || $test$plusargs("focus1")) begin : common_grid
     integer mw,md,ms,wb,dt,sk,go;
     for(mw=0;mw<10;mw=mw+1) begin
       case (mw)
         0: wb=120;
         1: wb=121;
         2: wb=127;
         3: wb=128;
         4: wb=160;
         5: wb=180;
         6: wb=181;
         7: wb=250;
         8: wb=500;
         9: wb=2000;
       endcase
       for(md=0;md<25;md=md+1) begin
         case (md)
           0: dt=-1;
           1: dt=0;
           2: dt=20;
           3: dt=40;
           4: dt=44;
           5: dt=45;
           6: dt=46;
           7: dt=60;
           8: dt=64;
           9: dt=70;
           10: dt=71;
           11: dt=72;
           12: dt=73;
           13: dt=74;
           14: dt=75;
           15: dt=80;
           16: dt=120;
           17: dt=200;
           18: dt=290;
           19: dt=292;
           20: dt=293;
           21: dt=294;
           22: dt=380;
           23: dt=382;
           24: dt=383;
         endcase
         for(ms=0;ms<27;ms=ms+1) begin
           case (ms)
             0: sk=-10000;
             1: sk=-750;
             2: sk=-500;
             3: sk=-300;
             4: sk=-250;
             5: sk=-200;
             6: sk=-181;
             7: sk=-180;
             8: sk=-160;
             9: sk=-128;
             10: sk=-120;
             11: sk=-64;
             12: sk=-1;
             13: sk=0;
             14: sk=1;
             15: sk=64;
             16: sk=120;
             17: sk=128;
             18: sk=160;
             19: sk=180;
             20: sk=181;
             21: sk=200;
             22: sk=250;
             23: sk=300;
             24: sk=500;
             25: sk=750;
             26: sk=10000;
           endcase
           go=$test$plusargs("grid1") || ((wb==120 || wb==121 || wb==128 || wb==181) &&
             (sk==-10000 || sk==-750 || sk==-1 || sk==0 || sk==1 || sk==750 || sk==10000));
           if(go) for(i=0;i<4;i=i+1) if($test$plusargs("grid1") || i==1) begin
             if(dt<0) tx(7,sk,wb,wb,0,i[0],i[1]);
             else tx(6,sk,wb,wb,(sk<0 ? -sk : sk)+dt,i[0],i[1]);
           end
         end
       end
     end
