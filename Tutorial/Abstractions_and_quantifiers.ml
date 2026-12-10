(Miz3_inline.theorem "@binding:Tutorial/Abstractions_and_quantifiers.ml:1:0:__miz3_expression_1_0:0" {miz|parameter Q be ?142974->bool;
parameter P be ?142986->bool;
((?(x:?142986).
      !(y:?142986).
          (P:?142986->bool) (x:?142986) = (P:?142986->bool) (y:?142986)) =
 (?(x:?142974). (Q:?142974->bool) (x:?142974)) =
 (!(y:?142974). (Q:?142974->bool) (y:?142974))) =
(?(x:?142974).
     !(y:?142974).
         (Q:?142974->bool) (x:?142974) = (Q:?142974->bool) (y:?142974)) =
(?(x:?142986). (P:?142986->bool) (x:?142986)) =
(!(y:?142986). (P:?142986->bool) (y:?142986)) [1] by MIZ3_HOL_RULE (MESON []
  (parse_term
     "((?x. !y. P(x) <=> P(y)) <=> ((?x. Q(x)) <=> (!y. Q(y)))) <=>\n  ((?x. !y. Q(x) <=> Q(y)) <=> ((?x. P(x)) <=> (!y. P(y))))"));
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/Abstractions_and_quantifiers.ml:5:0:__miz3_expression_5_0:0" {miz|parameter P Q be ?143088->?143088->bool;
(!(x:?143088) (y:?143088) (z:?143088).
     (P:?143088->?143088->bool) (x:?143088) (y:?143088) /\
     (P:?143088->?143088->bool) (y:?143088) (z:?143088)
     ==> (P:?143088->?143088->bool) (x:?143088) (z:?143088)) /\
(!(x:?143088) (y:?143088) (z:?143088).
     (Q:?143088->?143088->bool) (x:?143088) (y:?143088) /\
     (Q:?143088->?143088->bool) (y:?143088) (z:?143088)
     ==> (Q:?143088->?143088->bool) (x:?143088) (z:?143088)) /\
(!(x:?143088) (y:?143088).
     (P:?143088->?143088->bool) (x:?143088) (y:?143088)
     ==> (P:?143088->?143088->bool) (y:?143088) (x:?143088)) /\
(!(x:?143088) (y:?143088).
     (P:?143088->?143088->bool) (x:?143088) (y:?143088) \/
     (Q:?143088->?143088->bool) (x:?143088) (y:?143088))
==> (!(x:?143088) (y:?143088).
         (P:?143088->?143088->bool) (x:?143088) (y:?143088)) \/
    (!(x:?143088) (y:?143088).
         (Q:?143088->?143088->bool) (x:?143088) (y:?143088)) [1] by MIZ3_HOL_RULE (MESON []
  (parse_term
     "(!x y z. P x y /\\ P y z ==> P x z) /\\\n (!x y z. Q x y /\\ Q y z ==> Q x z) /\\\n (!x y. P x y ==> P y x) /\\\n (!x y. P x y \\/ Q x y)\n ==> (!x y. P x y) \\/ (!x y. Q x y)"));
|miz});;

let ewd1062 = (Miz3_inline.theorem "@binding:Tutorial/Abstractions_and_quantifiers.ml:12:4:ewd1062:0" {miz|parameter f g be num->num;
(!(x:num). (x:num) <= (x:num)) /\
(!(x:num) (y:num) (z:num).
     (x:num) <= (y:num) /\ (y:num) <= (z:num) ==> (x:num) <= (z:num)) /\
(!(x:num) (y:num).
     ((f:num->num) (x:num) <= (y:num)) =
     ((x:num) <= (g:num->num) (y:num)))
==> (!(x:num) (y:num).
         (x:num) <= (y:num)
         ==> (f:num->num) (x:num) <= (f:num->num) (y:num)) /\
    (!(x:num) (y:num).
         (x:num) <= (y:num)
         ==> (g:num->num) (x:num) <= (g:num->num) (y:num)) [1] by ACCEPT_TAC (MESON []
  (parse_term
     "(!x. x <= x) /\\\n  (!x y z. x <= y /\\ y <= z ==> x <= z) /\\\n  (!x y. f(x) <= y <=> x <= g(y))\n  ==> (!x y. x <= y ==> f(x) <= f(y)) /\\\n      (!x y. x <= y ==> g(x) <= g(y))"));
|miz});;

let ewd1062 = (Miz3_inline.theorem "@binding:Tutorial/Abstractions_and_quantifiers.ml:19:4:ewd1062:0" {miz|parameter f g be ?143269->?143269;
parameter R be ?143269->?143269->bool;
(!(x:?143269). (R:?143269->?143269->bool) (x:?143269) (x:?143269)) /\
(!(x:?143269) (y:?143269) (z:?143269).
     (R:?143269->?143269->bool) (x:?143269) (y:?143269) /\
     (R:?143269->?143269->bool) (y:?143269) (z:?143269)
     ==> (R:?143269->?143269->bool) (x:?143269) (z:?143269)) /\
(!(x:?143269) (y:?143269).
     (R:?143269->?143269->bool) ((f:?143269->?143269) (x:?143269))
     (y:?143269) =
     (R:?143269->?143269->bool) (x:?143269)
     ((g:?143269->?143269) (y:?143269)))
==> (!(x:?143269) (y:?143269).
         (R:?143269->?143269->bool) (x:?143269) (y:?143269)
         ==> (R:?143269->?143269->bool)
             ((f:?143269->?143269) (x:?143269))
             ((f:?143269->?143269) (y:?143269))) /\
    (!(x:?143269) (y:?143269).
         (R:?143269->?143269->bool) (x:?143269) (y:?143269)
         ==> (R:?143269->?143269->bool)
             ((g:?143269->?143269) (x:?143269))
             ((g:?143269->?143269) (y:?143269))) [1] by MIZ3_HOL_RULE (MESON []
  (parse_term
     "(!x. R x x) /\\\n  (!x y z. R x y /\\ R y z ==> R x z) /\\\n  (!x y. R (f x) y <=> R x (g y))\n  ==> (!x y. R x y ==> R (f x) (f y)) /\\\n      (!x y. R x y ==> R (g x) (g y))"));
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/Abstractions_and_quantifiers.ml:26:0:__miz3_expression_26_0:0" {miz|parameter f be ?143289->?143290;
parameter g be ?143290->?143289;
(?!(x:?143289).
     (g:?143290->?143289) ((f:?143289->?143290) (x:?143289)) =
     (x:?143289)) =
(?!(y:?143290).
     (f:?143289->?143290) ((g:?143290->?143289) (y:?143290)) =
     (y:?143290)) [1] by MIZ3_HOL_RULE (MESON [] (parse_term "(?!x. g(f x) = x) <=> (?!y. f(g y) = y)"));
|miz});;

(Miz3_inline.theorem "@binding:Tutorial/Abstractions_and_quantifiers.ml:28:0:__miz3_expression_28_0:0" {miz|parameter n m p be num;
(m:num) + (n:num) + (p:num) = (n:num) + (m:num) + (p:num) [1] by ACCEPT_TAC (MESON [ADD_ASSOC; ADD_SYM] (parse_term "m + (n + p) = n + (m + p)"));
|miz});;
