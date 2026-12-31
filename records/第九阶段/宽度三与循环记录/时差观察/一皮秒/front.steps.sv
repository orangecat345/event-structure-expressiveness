   end else if($test$plusargs("focus1")) begin : front_profile
     integer pulse;
     pulse=292;
     if($test$plusargs("profile=ssg_v0p81_125c")) pulse=233;
     if($test$plusargs("profile=ffg_v0p99_-40c")) pulse=122;
     if($test$plusargs("profile=ffg_v0p99_125c")) pulse=121;
     for(j=-750;j<=750;j=j+1)
       for(i=0;i<2;i=i+1)
         tx(7,j,pulse,pulse,0,0,i[0]);
