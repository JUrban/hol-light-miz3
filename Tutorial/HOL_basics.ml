(Miz3_inline.theorem "@binding:Tutorial/HOL_basics.ml:1:0:__miz3_expression_1_0:0" {miz|parameter y b a x be num;
((a:num) * (x:num) + (b:num) * (y:num) + (a:num) * (y:num)) EXP 3 +
((b:num) * (x:num)) EXP 3 +
((a:num) * (x:num) + (b:num) * (y:num) + (b:num) * (x:num)) EXP 3 +
((a:num) * (y:num)) EXP 3 =
((a:num) * (x:num) + (a:num) * (y:num) + (b:num) * (x:num)) EXP 3 +
((b:num) * (y:num)) EXP 3 +
((a:num) * (y:num) + (b:num) * (y:num) + (b:num) * (x:num)) EXP 3 +
((a:num) * (x:num)) EXP 3 [1] by ACCEPT_TAC (ARITH_RULE
  (parse_term
     "(a * x + b * y + a * y) EXP 3 + (b * x) EXP 3 +\n  (a * x + b * y + b * x) EXP 3 + (a * y) EXP 3 =\n  (a * x + a * y + b * x) EXP 3 + (b * y) EXP 3 +\n  (a * y + b * y + b * x) EXP 3 + (a * x) EXP 3"));
|miz});;
