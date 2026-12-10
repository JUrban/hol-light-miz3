(* ========================================================================= *)
(* General theory of state components (lenses).                              *)
(*                                                                           *)
(* This gives a hierarchical way of describing state using ":>" to compose,  *)
(* analogous to record components. The components are essentially just pairs *)
(* of reader and writer function, wrapped in a special type only for brevity *)
(* when stating component types explicitly. This idea is often called a      *)
(* "lens", (e.g. https://medium.com/javascript-scene/lenses-b85976cb0534).   *)
(*                                                                           *)
(* Ported from s2n-bignum (common/components.ml).                            *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Storing useful per-case theorems not true of a general component.         *)
(* ------------------------------------------------------------------------- *)

let component_read_write_thms = ref ([]:thm list);;

let add_component_read_write_thms l =
  component_read_write_thms := union l (!component_read_write_thms);;

let component_alias_thms = ref ([]:thm list);;

let valid_component_thms = ref ([]:thm list);;

let add_valid_component_thms l =
  valid_component_thms := union l (!valid_component_thms);;

let strongly_valid_component_thms = ref ([]:thm list);;

let add_strongly_valid_component_thms l =
  strongly_valid_component_thms :=
  union l (!strongly_valid_component_thms);;

let weakly_valid_component_thms = ref ([]:thm list);;

let add_weakly_valid_component_thms l =
  weakly_valid_component_thms :=
  union l (!weakly_valid_component_thms);;

let extensionally_valid_component_thms = ref ([]:thm list);;

let add_extensionally_valid_component_thms l =
  extensionally_valid_component_thms :=
  union l (!extensionally_valid_component_thms);;

let component_orthogonality_thms = ref ([]:thm list);;

let add_component_orthogonality_thms l =
  component_orthogonality_thms := union l (!component_orthogonality_thms);;

(* ------------------------------------------------------------------------- *)
(* Set up a type ":(S,V)component" for a component of type ":V" in a        *)
(* larger state space ":S", which is really just a reader function S->V      *)
(* and a writer function V->S->S updating the corresponding field.           *)
(* ------------------------------------------------------------------------- *)

let component_tybij =
  let th = Miz3_inline.prove(`?rw:(S->V)#(V->S->S). T`,("@binding:Library/components.ml:59:11:__miz3_local_2633:0", {miz|?(rw:(S->V)#(V->S->S)). (T:bool) [1] by REWRITE_TAC [];
|miz})) in
  REWRITE_RULE[]
   (new_type_definition "component" ("component","dest_component") th);;

let COMPONENT_INJ = Miz3_inline.prove
 (`!rw rw'. component rw = component rw' <=> rw = rw'`,
  ("@binding:Library/components.ml:63:4:COMPONENT_INJ:0", {miz|!(rw:(?142955->?142956)#(?142956->?142955->?142955)) (rw':(?142955->?142956)#(?142956->?142955->?142955)).
    ((component:(?142955->?142956)#(?142956->?142955->?142955)->(?142955,?142956)component)
     (rw:(?142955->?142956)#(?142956->?142955->?142955)) =
     (component:(?142955->?142956)#(?142956->?142955->?142955)->(?142955,?142956)component)
     (rw':(?142955->?142956)#(?142956->?142955->?142955))) =
    (rw:(?142955->?142956)#(?142956->?142955->?142955)) =
    (rw':(?142955->?142956)#(?142956->?142955->?142955)) [1] by MESON_TAC [component_tybij];
|miz}));;

let FORALL_COMPONENT = Miz3_inline.prove
 (`(!c:(S,V)component. P c) <=> !r w. P(component(r,w))`,
  ("@binding:Library/components.ml:67:4:FORALL_COMPONENT:0", {miz|parameter P be (S,V)component->bool;
(!(c:(S,V)component). (P:(S,V)component->bool) (c:(S,V)component)) =
(!(r:S->V) (w:V->S->S).
     (P:(S,V)component->bool)
     ((component:(S->V)#(V->S->S)->(S,V)component)
     ((r:S->V),(w:V->S->S)))) [1] by MESON_TAC [component_tybij; PAIR];
|miz}));;

let EXISTS_COMPONENT = Miz3_inline.prove
 (`(?c:(S,V)component. P c) <=> ?r w. P(component(r,w))`,
  ("@binding:Library/components.ml:71:4:EXISTS_COMPONENT:0", {miz|parameter P be (S,V)component->bool;
(?(c:(S,V)component). (P:(S,V)component->bool) (c:(S,V)component)) =
(?(r:S->V) (w:V->S->S).
     (P:(S,V)component->bool)
     ((component:(S->V)#(V->S->S)->(S,V)component)
     ((r:S->V),(w:V->S->S)))) [1] by MESON_TAC [component_tybij; PAIR];
|miz}));;

let read_def = new_definition
 `read (c:(S,V)component) = FST(dest_component c)`;;

let write_def = new_definition
 `write (c:(S,V)component) = SND(dest_component c)`;;

let read = Miz3_inline.prove
 (`!(r:S->V) w. read(component(r,w)) = r`,
  ("@binding:Library/components.ml:81:4:read:0", {miz|!(r:S->V) (w:V->S->S).
    (read:(S,V)component->S->V)
    ((component:(S->V)#(V->S->S)->(S,V)component)
    ((r:S->V),(w:V->S->S))) =
    (r:S->V) [1] by REWRITE_TAC [read_def; component_tybij];
|miz}));;

let write = Miz3_inline.prove
 (`!(r:S->V) w. write(component(r,w)) = w`,
  ("@binding:Library/components.ml:85:4:write:0", {miz|!(r:S->V) (w:V->S->S).
    (write:(S,V)component->V->S->S)
    ((component:(S->V)#(V->S->S)->(S,V)component)
    ((r:S->V),(w:V->S->S))) =
    (w:V->S->S) [1] by REWRITE_TAC [write_def; component_tybij];
|miz}));;

let COMPONENT_EQ = Miz3_inline.prove
 (`!c1 c2. c1 = c2 <=> read c1 = read c2 /\ write c1 = write c2`,
  ("@binding:Library/components.ml:89:4:COMPONENT_EQ:0", {miz|!(c1:(?143107,?143106)component) (c2:(?143107,?143106)component).
    ((c1:(?143107,?143106)component) = (c2:(?143107,?143106)component)) =
    ((read:(?143107,?143106)component->?143107->?143106)
     (c1:(?143107,?143106)component) =
     (read:(?143107,?143106)component->?143107->?143106)
     (c2:(?143107,?143106)component) /\
     (write:(?143107,?143106)component->?143106->?143107->?143107)
     (c1:(?143107,?143106)component) =
     (write:(?143107,?143106)component->?143106->?143107->?143107)
     (c2:(?143107,?143106)component)) [1] by REWRITE_TAC [COMPONENT_INJ; FORALL_COMPONENT; read; write; PAIR_EQ];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* A sort of identity for state components, corresponding to the full state. *)
(* ------------------------------------------------------------------------- *)

let entirety = new_definition
 `entirety = component((\s:S. s),(\x:S s:S. x))`;;

let READ_ENTIRETY = Miz3_inline.prove
 (`read entirety = I /\ (!s. read entirety s = s)`,
  ("@binding:Library/components.ml:100:4:READ_ENTIRETY:0", {miz|(read:(?143135,?143135)component->?143135->?143135)
(entirety:(?143135,?143135)component) =
(I:?143135->?143135) /\
(!(s:?143147).
     (read:(?143147,?143147)component->?143147->?143147)
     (entirety:(?143147,?143147)component)
     (s:?143147) =
     (s:?143147)) [1] by REWRITE_TAC [read; entirety; I_THM; FUN_EQ_THM];
|miz}));;

let WRITE_ENTIRETY = Miz3_inline.prove
 (`(!y. write entirety y = \s. y) /\ (!s y. write entirety y s = y)`,
  ("@binding:Library/components.ml:104:4:WRITE_ENTIRETY:0", {miz|(!(y:?143163).
     (write:(?143163,?143163)component->?143163->?143163->?143163)
     (entirety:(?143163,?143163)component)
     (y:?143163) =
     (\(s:?143163). (y:?143163))) /\
(!(s:?143181) (y:?143181).
     (write:(?143181,?143181)component->?143181->?143181->?143181)
     (entirety:(?143181,?143181)component)
     (y:?143181)
     (s:?143181) =
     (y:?143181)) [1] by REWRITE_TAC [write; entirety; I_THM; FUN_EQ_THM];
|miz}));;

let READ_WRITE_ENTIRETY = Miz3_inline.prove
 (`!y s. read entirety (write entirety y s) = y`,
  ("@binding:Library/components.ml:108:4:READ_WRITE_ENTIRETY:0", {miz|!(y:?143204) (s:?143204).
    (read:(?143204,?143204)component->?143204->?143204)
    (entirety:(?143204,?143204)component)
    ((write:(?143204,?143204)component->?143204->?143204->?143204)
     (entirety:(?143204,?143204)component)
     (y:?143204)
    (s:?143204)) =
    (y:?143204) [1] by REWRITE_TAC [WRITE_ENTIRETY; READ_ENTIRETY; I_DEF];
|miz}));;

add_component_read_write_thms [READ_WRITE_ENTIRETY];;

(* ------------------------------------------------------------------------- *)
(* Composition operation on state components.                                *)
(* ------------------------------------------------------------------------- *)

parse_as_infix(":>",(28,"right"));;

let component_compose = new_definition
  `(c1:(S,T)component) :> (c2:(T,U)component) =
        component((read c2 o read c1),
                  (\v s. write c1 (write c2 v (read c1 s)) s))`;;

let COMPONENT_COMPOSE_ASSOC = Miz3_inline.prove
 (`!sc1 sc2 sc3. sc1 :> (sc2 :> sc3) = (sc1 :> sc2) :> sc3`,
  ("@binding:Library/components.ml:125:4:COMPONENT_COMPOSE_ASSOC:0", {miz|!(sc1:(?143281,?143271)component) (sc2:(?143271,?143270)component) (sc3:(?143270,?143277)component).
    (sc1:(?143281,?143271)component) :>
    (sc2:(?143271,?143270)component) :>
    (sc3:(?143270,?143277)component) =
    ((sc1:(?143281,?143271)component) :>
     (sc2:(?143271,?143270)component)) :>
    (sc3:(?143270,?143277)component) [1] by REWRITE_TAC [FORALL_COMPONENT; component_compose; read; write; o_DEF];
|miz}));;

let READ_COMPONENT_COMPOSE = Miz3_inline.prove
 (`!sc1 sc2 s. read (sc1 :> sc2) s = read sc2 (read sc1 s)`,
  ("@binding:Library/components.ml:129:4:READ_COMPONENT_COMPOSE:0", {miz|!(sc1:(?143306,?143305)component) (sc2:(?143305,?143307)component) (s:?143306).
    (read:(?143306,?143307)component->?143306->?143307)
    ((sc1:(?143306,?143305)component) :>
     (sc2:(?143305,?143307)component))
    (s:?143306) =
    (read:(?143305,?143307)component->?143305->?143307)
    (sc2:(?143305,?143307)component)
    ((read:(?143306,?143305)component->?143306->?143305)
     (sc1:(?143306,?143305)component)
    (s:?143306)) [1] by REWRITE_TAC [FORALL_COMPONENT; read; component_compose; read; write; o_DEF];
|miz}));;

let WRITE_COMPONENT_COMPOSE = Miz3_inline.prove
 (`!sc1 sc2 s x. write (sc1 :> sc2) x s =
                 write sc1 (write sc2 x (read sc1 s)) s`,
  ("@binding:Library/components.ml:133:4:WRITE_COMPONENT_COMPOSE:0", {miz|!(sc1:(?143344,?143343)component) (sc2:(?143343,?143345)component) (s:?143344) 
    (x:?143345).
    (write:(?143344,?143345)component->?143345->?143344->?143344)
    ((sc1:(?143344,?143343)component) :>
     (sc2:(?143343,?143345)component))
    (x:?143345)
    (s:?143344) =
    (write:(?143344,?143343)component->?143343->?143344->?143344)
    (sc1:(?143344,?143343)component)
    ((write:(?143343,?143345)component->?143345->?143343->?143343)
     (sc2:(?143343,?143345)component)
     (x:?143345)
    ((read:(?143344,?143343)component->?143344->?143343)
     (sc1:(?143344,?143343)component)
    (s:?143344)))
    (s:?143344) [1] by REWRITE_TAC [FORALL_COMPONENT; read; write; component_compose];
|miz}));;

let COMPOSE_ENTIRETY = Miz3_inline.prove
 (`(!c. c :> entirety = c) /\ (!c. entirety :> c = c)`,
  ("@binding:Library/components.ml:138:4:COMPOSE_ENTIRETY:0", {miz|(!(c:(?143373,?143375)component).
     (c:(?143373,?143375)component) :>
     (entirety:(?143375,?143375)component) =
     (c:(?143373,?143375)component)) /\
(!(c:(?143388,?143387)component).
     (entirety:(?143388,?143388)component) :>
     (c:(?143388,?143387)component) =
     (c:(?143388,?143387)component)) [1] by REWRITE_TAC
  [FORALL_COMPONENT;
  component_compose;
  entirety;
  FUN_EQ_THM;
  read;
  write;
  COMPONENT_EQ;
  o_DEF];
|miz}));;

let READ_WRITE_COMPONENT_COMPOSE = Miz3_inline.prove
 (`!sc1 sc2.
        (!y s. read sc1 (write sc1 y s) = y) /\
        (!y s. read sc2 (write sc2 y s) = y)
        ==> !y s. read (sc1 :> sc2) (write (sc1 :> sc2) y s) = y`,
  ("@binding:Library/components.ml:143:4:READ_WRITE_COMPONENT_COMPOSE:0", {miz|!(sc1:(?143470,?143433)component) (sc2:(?143433,?143430)component).
    (!(y:?143433) (s:?143470).
         (read:(?143470,?143433)component->?143470->?143433)
         (sc1:(?143470,?143433)component)
         ((write:(?143470,?143433)component->?143433->?143470->?143470)
          (sc1:(?143470,?143433)component)
          (y:?143433)
         (s:?143470)) =
         (y:?143433)) /\
    (!(y:?143430) (s:?143433).
         (read:(?143433,?143430)component->?143433->?143430)
         (sc2:(?143433,?143430)component)
         ((write:(?143433,?143430)component->?143430->?143433->?143433)
          (sc2:(?143433,?143430)component)
          (y:?143430)
         (s:?143433)) =
         (y:?143430))
    ==> (!(y:?143430) (s:?143470).
             (read:(?143470,?143430)component->?143470->?143430)
             ((sc1:(?143470,?143433)component) :>
              (sc2:(?143433,?143430)component))
             ((write:(?143470,?143430)component->?143430->?143470->?143470)
              ((sc1:(?143470,?143433)component) :>
               (sc2:(?143433,?143430)component))
              (y:?143430)
             (s:?143470)) =
             (y:?143430)) [1] by SIMP_TAC [READ_COMPONENT_COMPOSE; WRITE_COMPONENT_COMPOSE];
|miz}));;

(* ------------------------------------------------------------------------- *)
(* Individual read-versus-write properties                                   *)
(* ------------------------------------------------------------------------- *)

let read_over_write = new_definition
 `read_over_write (c:(S,A)component) <=>
        !y s. read c (write c y s) = y`;;

let write_over_write = new_definition
 `write_over_write (c:(S,A)component) <=>
        !y z s. write c z (write c y s) = write c z s`;;

let write_over_read = new_definition
 `write_over_read (c:(S,A)component) <=>
     !s. write c (read c s) s = s`;;

let weak_read_over_write = new_definition
 `weak_read_over_write (c:(S,A)component) <=>
        ?f. !y s. read c (write c y s) = f y`;;

(* ------------------------------------------------------------------------- *)
(* Valid state components.                                                   *)
(* ------------------------------------------------------------------------- *)

let valid_component = define
 `valid_component c <=>
        (!y s. read c (write c y s) = y) /\
        (!y z s. write c z (write c y s) = write c z s)`;;

let VALID_COMPONENT_COMPOSE = Miz3_inline.prove
 (`!c1 c2. valid_component c1 /\ valid_component c2
           ==> valid_component(c1 :> c2)`,
  ("@binding:Library/components.ml:179:4:VALID_COMPONENT_COMPOSE:0", {miz|!(c1:(?143649,?143652)component) (c2:(?143652,?143653)component).
    (valid_component:(?143649,?143652)component->bool)
    (c1:(?143649,?143652)component) /\
    (valid_component:(?143652,?143653)component->bool)
    (c2:(?143652,?143653)component)
    ==> (valid_component:(?143649,?143653)component->bool)
        ((c1:(?143649,?143652)component) :>
         (c2:(?143652,?143653)component)) [1]
proof
  let c1 be (?143649,?143652)component;
  let c2 be (?143652,?143653)component;
  (!(y:?143653) (z:?143653) (s:?143652).
       (write:(?143652,?143653)component->?143653->?143652->?143652)
       (c2:(?143652,?143653)component)
       (z:?143653)
       ((write:(?143652,?143653)component->?143653->?143652->?143652)
        (c2:(?143652,?143653)component)
        (y:?143653)
       (s:?143652)) =
       (write:(?143652,?143653)component->?143653->?143652->?143652)
       (c2:(?143652,?143653)component)
       (z:?143653)
       (s:?143652))
  ==> (!(y:?143653) (s:?143652).
           (read:(?143652,?143653)component->?143652->?143653)
           (c2:(?143652,?143653)component)
           ((write:(?143652,?143653)component->?143653->?143652->?143652)
            (c2:(?143652,?143653)component)
            (y:?143653)
           (s:?143652)) =
           (y:?143653))
  ==> (!(y:?143652) (z:?143652) (s:?143649).
           (write:(?143649,?143652)component->?143652->?143649->?143649)
           (c1:(?143649,?143652)component)
           (z:?143652)
           ((write:(?143649,?143652)component->?143652->?143649->?143649)
            (c1:(?143649,?143652)component)
            (y:?143652)
           (s:?143649)) =
           (write:(?143649,?143652)component->?143652->?143649->?143649)
           (c1:(?143649,?143652)component)
           (z:?143652)
           (s:?143649))
  ==> (!(y:?143652) (s:?143649).
           (read:(?143649,?143652)component->?143649->?143652)
           (c1:(?143649,?143652)component)
           ((write:(?143649,?143652)component->?143652->?143649->?143649)
            (c1:(?143649,?143652)component)
            (y:?143652)
           (s:?143649)) =
           (y:?143652))
  ==> (!(y:?143653) (s:?143649).
           (read:(?143649,?143653)component->?143649->?143653)
           ((c1:(?143649,?143652)component) :>
            (c2:(?143652,?143653)component))
           ((write:(?143649,?143653)component->?143653->?143649->?143649)
            ((c1:(?143649,?143652)component) :>
             (c2:(?143652,?143653)component))
            (y:?143653)
           (s:?143649)) =
           (y:?143653)) /\
      (!(y:?143653) (z:?143653) (s:?143649).
           (write:(?143649,?143653)component->?143653->?143649->?143649)
           ((c1:(?143649,?143652)component) :>
            (c2:(?143652,?143653)component))
           (z:?143653)
           ((write:(?143649,?143653)component->?143653->?143649->?143649)
            ((c1:(?143649,?143652)component) :>
             (c2:(?143652,?143653)component))
            (y:?143653)
           (s:?143649)) =
           (write:(?143649,?143653)component->?143653->?143649->?143649)
           ((c1:(?143649,?143652)component) :>
            (c2:(?143652,?143653)component))
           (z:?143653)
           (s:?143649)) [2]
  proof
    assume !(y:?143653) (z:?143653) (s:?143652).
               (write:(?143652,?143653)component->?143653->?143652->?143652)
               (c2:(?143652,?143653)component)
               (z:?143653)
               ((write:(?143652,?143653)component->?143653->?143652->?143652)
                (c2:(?143652,?143653)component)
                (y:?143653)
               (s:?143652)) =
               (write:(?143652,?143653)component->?143653->?143652->?143652)
               (c2:(?143652,?143653)component)
               (z:?143653)
               (s:?143652) [3];
    assume !(y:?143653) (s:?143652).
               (read:(?143652,?143653)component->?143652->?143653)
               (c2:(?143652,?143653)component)
               ((write:(?143652,?143653)component->?143653->?143652->?143652)
                (c2:(?143652,?143653)component)
                (y:?143653)
               (s:?143652)) =
               (y:?143653) [4];
    assume !(y:?143652) (z:?143652) (s:?143649).
               (write:(?143649,?143652)component->?143652->?143649->?143649)
               (c1:(?143649,?143652)component)
               (z:?143652)
               ((write:(?143649,?143652)component->?143652->?143649->?143649)
                (c1:(?143649,?143652)component)
                (y:?143652)
               (s:?143649)) =
               (write:(?143649,?143652)component->?143652->?143649->?143649)
               (c1:(?143649,?143652)component)
               (z:?143652)
               (s:?143649) [5];
    assume !(y:?143652) (s:?143649).
               (read:(?143649,?143652)component->?143649->?143652)
               (c1:(?143649,?143652)component)
               ((write:(?143649,?143652)component->?143652->?143649->?143649)
                (c1:(?143649,?143652)component)
                (y:?143652)
               (s:?143649)) =
               (y:?143652) [6];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""] (ASM_REWRITE_TAC [WRITE_COMPONENT_COMPOSE; READ_COMPONENT_COMPOSE]),6,5,4,3;
  ((!(y:?143652) (s:?143649).
        (read:(?143649,?143652)component->?143649->?143652)
        (c1:(?143649,?143652)component)
        ((write:(?143649,?143652)component->?143652->?143649->?143649)
         (c1:(?143649,?143652)component)
         (y:?143652)
        (s:?143649)) =
        (y:?143652)) /\
   (!(y:?143652) (z:?143652) (s:?143649).
        (write:(?143649,?143652)component->?143652->?143649->?143649)
        (c1:(?143649,?143652)component)
        (z:?143652)
        ((write:(?143649,?143652)component->?143652->?143649->?143649)
         (c1:(?143649,?143652)component)
         (y:?143652)
        (s:?143649)) =
        (write:(?143649,?143652)component->?143652->?143649->?143649)
        (c1:(?143649,?143652)component)
        (z:?143652)
        (s:?143649))) /\
  (!(y:?143653) (s:?143652).
       (read:(?143652,?143653)component->?143652->?143653)
       (c2:(?143652,?143653)component)
       ((write:(?143652,?143653)component->?143653->?143652->?143652)
        (c2:(?143652,?143653)component)
        (y:?143653)
       (s:?143652)) =
       (y:?143653)) /\
  (!(y:?143653) (z:?143653) (s:?143652).
       (write:(?143652,?143653)component->?143653->?143652->?143652)
       (c2:(?143652,?143653)component)
       (z:?143653)
       ((write:(?143652,?143653)component->?143653->?143652->?143652)
        (c2:(?143652,?143653)component)
        (y:?143653)
       (s:?143652)) =
       (write:(?143652,?143653)component->?143653->?143652->?143652)
       (c2:(?143652,?143653)component)
       (z:?143653)
       (s:?143652))
  ==> (!(y:?143653) (s:?143649).
           (read:(?143649,?143653)component->?143649->?143653)
           ((c1:(?143649,?143652)component) :>
            (c2:(?143652,?143653)component))
           ((write:(?143649,?143653)component->?143653->?143649->?143649)
            ((c1:(?143649,?143652)component) :>
             (c2:(?143652,?143653)component))
            (y:?143653)
           (s:?143649)) =
           (y:?143653)) /\
      (!(y:?143653) (z:?143653) (s:?143649).
           (write:(?143649,?143653)component->?143653->?143649->?143649)
           ((c1:(?143649,?143652)component) :>
            (c2:(?143652,?143653)component))
           (z:?143653)
           ((write:(?143649,?143653)component->?143653->?143649->?143649)
            ((c1:(?143649,?143652)component) :>
             (c2:(?143652,?143653)component))
            (y:?143653)
           (s:?143649)) =
           (write:(?143649,?143653)component->?143653->?143649->?143649)
           ((c1:(?143649,?143652)component) :>
            (c2:(?143652,?143653)component))
           (z:?143653)
           (s:?143649)) [7] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valid_component]),7;
|miz}));;

let VALID_COMPONENT_ENTIRETY = Miz3_inline.prove
 (`valid_component entirety`,
  ("@binding:Library/components.ml:185:4:VALID_COMPONENT_ENTIRETY:0", {miz|(valid_component:(?143666,?143666)component->bool)
(entirety:(?143666,?143666)component) [1] by REWRITE_TAC [valid_component; WRITE_ENTIRETY; READ_ENTIRETY; I_DEF];
|miz}));;

add_valid_component_thms [VALID_COMPONENT_ENTIRETY];;

(* ------------------------------------------------------------------------- *)
(* A slightly weaker version where writes may be modified (e.g. truncated).  *)
(* ------------------------------------------------------------------------- *)

let weakly_valid_component = define
 `weakly_valid_component c <=>
        (?f. !y s. read c (write c y s) = f y) /\
        (!y z s. write c z (write c y s) = write c z s)`;;

let VALID_IMP_WEAKLY_VALID_COMPONENT = Miz3_inline.prove
 (`!c:(S,V)component. valid_component c ==> weakly_valid_component c`,
  ("@binding:Library/components.ml:200:4:VALID_IMP_WEAKLY_VALID_COMPONENT:0", {miz|!(c:(S,V)component).
    (valid_component:(S,V)component->bool) (c:(S,V)component)
    ==> (weakly_valid_component:(S,V)component->bool)
        (c:(S,V)component) [1]
proof
  !(c:(S,V)component).
      (!(y:V) (z:V) (s:S).
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
           (s:S)) =
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           (s:S))
      ==> (!(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V))
      ==> (?(f:V->V).
               !(y:V) (s:S).
                   (read:(S,V)component->S->V) (c:(S,V)component)
                   ((write:(S,V)component->V->S->S) (c:(S,V)component)
                    (y:V)
                   (s:S)) =
                   (f:V->V) (y:V)) [2]
  proof
    let c be (S,V)component;
    assume !(y:V) (z:V) (s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               (s:S) [3];
    assume !(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V) [4];
    !(y:V). (y:V) = (\(x:V). (x:V)) (y:V) [5]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC [])),4,3;
    ?(f:V->V). !(y:V). (y:V) = (f:V->V) (y:V) [6]
      by MIZ3_HOL_BRANCHES [""; ""] 1 (EXISTS_TAC (parse_term "\\x:V. x")),4,3,5;
  qed by MIZ3_HOL_BRANCHES [""; ""] 1 (ASM_REWRITE_TAC []),4,3,6;
  !(y:V) (z:V) (c:(S,V)component) (s:S).
      (!(y:V) (z:V) (s:S).
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
           (s:S)) =
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           (s:S))
      ==> (!(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V))
      ==> (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
          ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
          (s:S)) =
          (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
          (s:S) [7]
  proof
    let y z be V;
    let c be (S,V)component;
    let s be S;
    assume !(y:V) (z:V) (s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               (s:S) [8];
    assume !(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V) [9];
  qed by MIZ3_HOL_CONTEXT [""; ""] (ASM_REWRITE_TAC []),9,8;
  !(c:(S,V)component).
      (!(y:V) (s:S).
           (read:(S,V)component->S->V) (c:(S,V)component)
           ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
           (s:S)) =
           (y:V)) /\
      (!(y:V) (z:V) (s:S).
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
           (s:S)) =
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           (s:S))
      ==> (?(f:V->V).
               !(y:V) (s:S).
                   (read:(S,V)component->S->V) (c:(S,V)component)
                   ((write:(S,V)component->V->S->S) (c:(S,V)component)
                    (y:V)
                   (s:S)) =
                   (f:V->V) (y:V)) /\
          (!(y:V) (z:V) (s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               (s:S)) [10]
    by MIZ3_HOL_BRANCHES [] 2 (REPEAT STRIP_TAC),2,7;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [valid_component; weakly_valid_component]),10;
|miz}));;

let WEAKLY_VALID_COMPONENT_ENTIRETY = Miz3_inline.prove
 (`weakly_valid_component entirety`,
  ("@binding:Library/components.ml:206:4:WEAKLY_VALID_COMPONENT_ENTIRETY:0", {miz|(weakly_valid_component:(?143748,?143748)component->bool)
(entirety:(?143748,?143748)component) [1] by SIMP_TAC [VALID_IMP_WEAKLY_VALID_COMPONENT; VALID_COMPONENT_ENTIRETY];
|miz}));;

add_weakly_valid_component_thms [WEAKLY_VALID_COMPONENT_ENTIRETY];;

(* ------------------------------------------------------------------------- *)
(* A stronger notion more in line with our expectations.                     *)
(* ------------------------------------------------------------------------- *)

let strongly_valid_component = define
 `strongly_valid_component c <=>
        (!y s. read c (write c y s) = y) /\
        (!s. write c (read c s) s = s) /\
        (!y z s. write c z (write c y s) = write c z s)`;;

let STRONGLY_VALID_IMP_VALID_COMPONENT = Miz3_inline.prove
 (`!c:(S,V)component. strongly_valid_component c ==> valid_component c`,
  ("@binding:Library/components.ml:222:4:STRONGLY_VALID_IMP_VALID_COMPONENT:0", {miz|!(c:(S,V)component).
    (strongly_valid_component:(S,V)component->bool) (c:(S,V)component)
    ==> (valid_component:(S,V)component->bool) (c:(S,V)component) [1] by SIMP_TAC [valid_component; strongly_valid_component];
|miz}));;

let STRONGLY_VALID_COMPONENT_COMPOSE = Miz3_inline.prove
 (`!c1 c2. strongly_valid_component c1 /\ strongly_valid_component c2
           ==> strongly_valid_component(c1 :> c2)`,
  ("@binding:Library/components.ml:226:4:STRONGLY_VALID_COMPONENT_COMPOSE:0", {miz|!(c1:(?143850,?143853)component) (c2:(?143853,?143854)component).
    (strongly_valid_component:(?143850,?143853)component->bool)
    (c1:(?143850,?143853)component) /\
    (strongly_valid_component:(?143853,?143854)component->bool)
    (c2:(?143853,?143854)component)
    ==> (strongly_valid_component:(?143850,?143854)component->bool)
        ((c1:(?143850,?143853)component) :>
         (c2:(?143853,?143854)component)) [1]
proof
  let c1 be (?143850,?143853)component;
  let c2 be (?143853,?143854)component;
  (!(y:?143854) (z:?143854) (s:?143853).
       (write:(?143853,?143854)component->?143854->?143853->?143853)
       (c2:(?143853,?143854)component)
       (z:?143854)
       ((write:(?143853,?143854)component->?143854->?143853->?143853)
        (c2:(?143853,?143854)component)
        (y:?143854)
       (s:?143853)) =
       (write:(?143853,?143854)component->?143854->?143853->?143853)
       (c2:(?143853,?143854)component)
       (z:?143854)
       (s:?143853))
  ==> (!(s:?143853).
           (write:(?143853,?143854)component->?143854->?143853->?143853)
           (c2:(?143853,?143854)component)
           ((read:(?143853,?143854)component->?143853->?143854)
            (c2:(?143853,?143854)component)
           (s:?143853))
           (s:?143853) =
           (s:?143853))
  ==> (!(y:?143854) (s:?143853).
           (read:(?143853,?143854)component->?143853->?143854)
           (c2:(?143853,?143854)component)
           ((write:(?143853,?143854)component->?143854->?143853->?143853)
            (c2:(?143853,?143854)component)
            (y:?143854)
           (s:?143853)) =
           (y:?143854))
  ==> (!(y:?143853) (z:?143853) (s:?143850).
           (write:(?143850,?143853)component->?143853->?143850->?143850)
           (c1:(?143850,?143853)component)
           (z:?143853)
           ((write:(?143850,?143853)component->?143853->?143850->?143850)
            (c1:(?143850,?143853)component)
            (y:?143853)
           (s:?143850)) =
           (write:(?143850,?143853)component->?143853->?143850->?143850)
           (c1:(?143850,?143853)component)
           (z:?143853)
           (s:?143850))
  ==> (!(s:?143850).
           (write:(?143850,?143853)component->?143853->?143850->?143850)
           (c1:(?143850,?143853)component)
           ((read:(?143850,?143853)component->?143850->?143853)
            (c1:(?143850,?143853)component)
           (s:?143850))
           (s:?143850) =
           (s:?143850))
  ==> (!(y:?143853) (s:?143850).
           (read:(?143850,?143853)component->?143850->?143853)
           (c1:(?143850,?143853)component)
           ((write:(?143850,?143853)component->?143853->?143850->?143850)
            (c1:(?143850,?143853)component)
            (y:?143853)
           (s:?143850)) =
           (y:?143853))
  ==> (!(y:?143854) (s:?143850).
           (read:(?143850,?143854)component->?143850->?143854)
           ((c1:(?143850,?143853)component) :>
            (c2:(?143853,?143854)component))
           ((write:(?143850,?143854)component->?143854->?143850->?143850)
            ((c1:(?143850,?143853)component) :>
             (c2:(?143853,?143854)component))
            (y:?143854)
           (s:?143850)) =
           (y:?143854)) /\
      (!(s:?143850).
           (write:(?143850,?143854)component->?143854->?143850->?143850)
           ((c1:(?143850,?143853)component) :>
            (c2:(?143853,?143854)component))
           ((read:(?143850,?143854)component->?143850->?143854)
            ((c1:(?143850,?143853)component) :>
             (c2:(?143853,?143854)component))
           (s:?143850))
           (s:?143850) =
           (s:?143850)) /\
      (!(y:?143854) (z:?143854) (s:?143850).
           (write:(?143850,?143854)component->?143854->?143850->?143850)
           ((c1:(?143850,?143853)component) :>
            (c2:(?143853,?143854)component))
           (z:?143854)
           ((write:(?143850,?143854)component->?143854->?143850->?143850)
            ((c1:(?143850,?143853)component) :>
             (c2:(?143853,?143854)component))
            (y:?143854)
           (s:?143850)) =
           (write:(?143850,?143854)component->?143854->?143850->?143850)
           ((c1:(?143850,?143853)component) :>
            (c2:(?143853,?143854)component))
           (z:?143854)
           (s:?143850)) [2]
  proof
    assume !(y:?143854) (z:?143854) (s:?143853).
               (write:(?143853,?143854)component->?143854->?143853->?143853)
               (c2:(?143853,?143854)component)
               (z:?143854)
               ((write:(?143853,?143854)component->?143854->?143853->?143853)
                (c2:(?143853,?143854)component)
                (y:?143854)
               (s:?143853)) =
               (write:(?143853,?143854)component->?143854->?143853->?143853)
               (c2:(?143853,?143854)component)
               (z:?143854)
               (s:?143853) [3];
    assume !(s:?143853).
               (write:(?143853,?143854)component->?143854->?143853->?143853)
               (c2:(?143853,?143854)component)
               ((read:(?143853,?143854)component->?143853->?143854)
                (c2:(?143853,?143854)component)
               (s:?143853))
               (s:?143853) =
               (s:?143853) [4];
    assume !(y:?143854) (s:?143853).
               (read:(?143853,?143854)component->?143853->?143854)
               (c2:(?143853,?143854)component)
               ((write:(?143853,?143854)component->?143854->?143853->?143853)
                (c2:(?143853,?143854)component)
                (y:?143854)
               (s:?143853)) =
               (y:?143854) [5];
    assume !(y:?143853) (z:?143853) (s:?143850).
               (write:(?143850,?143853)component->?143853->?143850->?143850)
               (c1:(?143850,?143853)component)
               (z:?143853)
               ((write:(?143850,?143853)component->?143853->?143850->?143850)
                (c1:(?143850,?143853)component)
                (y:?143853)
               (s:?143850)) =
               (write:(?143850,?143853)component->?143853->?143850->?143850)
               (c1:(?143850,?143853)component)
               (z:?143853)
               (s:?143850) [6];
    assume !(s:?143850).
               (write:(?143850,?143853)component->?143853->?143850->?143850)
               (c1:(?143850,?143853)component)
               ((read:(?143850,?143853)component->?143850->?143853)
                (c1:(?143850,?143853)component)
               (s:?143850))
               (s:?143850) =
               (s:?143850) [7];
    assume !(y:?143853) (s:?143850).
               (read:(?143850,?143853)component->?143850->?143853)
               (c1:(?143850,?143853)component)
               ((write:(?143850,?143853)component->?143853->?143850->?143850)
                (c1:(?143850,?143853)component)
                (y:?143853)
               (s:?143850)) =
               (y:?143853) [8];
  qed
    by MIZ3_HOL_CONTEXT [""; ""; ""; ""; ""; ""] (ASM_REWRITE_TAC [WRITE_COMPONENT_COMPOSE; READ_COMPONENT_COMPOSE]),8,7,6,5,4,3;
  ((!(y:?143853) (s:?143850).
        (read:(?143850,?143853)component->?143850->?143853)
        (c1:(?143850,?143853)component)
        ((write:(?143850,?143853)component->?143853->?143850->?143850)
         (c1:(?143850,?143853)component)
         (y:?143853)
        (s:?143850)) =
        (y:?143853)) /\
   (!(s:?143850).
        (write:(?143850,?143853)component->?143853->?143850->?143850)
        (c1:(?143850,?143853)component)
        ((read:(?143850,?143853)component->?143850->?143853)
         (c1:(?143850,?143853)component)
        (s:?143850))
        (s:?143850) =
        (s:?143850)) /\
   (!(y:?143853) (z:?143853) (s:?143850).
        (write:(?143850,?143853)component->?143853->?143850->?143850)
        (c1:(?143850,?143853)component)
        (z:?143853)
        ((write:(?143850,?143853)component->?143853->?143850->?143850)
         (c1:(?143850,?143853)component)
         (y:?143853)
        (s:?143850)) =
        (write:(?143850,?143853)component->?143853->?143850->?143850)
        (c1:(?143850,?143853)component)
        (z:?143853)
        (s:?143850))) /\
  (!(y:?143854) (s:?143853).
       (read:(?143853,?143854)component->?143853->?143854)
       (c2:(?143853,?143854)component)
       ((write:(?143853,?143854)component->?143854->?143853->?143853)
        (c2:(?143853,?143854)component)
        (y:?143854)
       (s:?143853)) =
       (y:?143854)) /\
  (!(s:?143853).
       (write:(?143853,?143854)component->?143854->?143853->?143853)
       (c2:(?143853,?143854)component)
       ((read:(?143853,?143854)component->?143853->?143854)
        (c2:(?143853,?143854)component)
       (s:?143853))
       (s:?143853) =
       (s:?143853)) /\
  (!(y:?143854) (z:?143854) (s:?143853).
       (write:(?143853,?143854)component->?143854->?143853->?143853)
       (c2:(?143853,?143854)component)
       (z:?143854)
       ((write:(?143853,?143854)component->?143854->?143853->?143853)
        (c2:(?143853,?143854)component)
        (y:?143854)
       (s:?143853)) =
       (write:(?143853,?143854)component->?143854->?143853->?143853)
       (c2:(?143853,?143854)component)
       (z:?143854)
       (s:?143853))
  ==> (!(y:?143854) (s:?143850).
           (read:(?143850,?143854)component->?143850->?143854)
           ((c1:(?143850,?143853)component) :>
            (c2:(?143853,?143854)component))
           ((write:(?143850,?143854)component->?143854->?143850->?143850)
            ((c1:(?143850,?143853)component) :>
             (c2:(?143853,?143854)component))
            (y:?143854)
           (s:?143850)) =
           (y:?143854)) /\
      (!(s:?143850).
           (write:(?143850,?143854)component->?143854->?143850->?143850)
           ((c1:(?143850,?143853)component) :>
            (c2:(?143853,?143854)component))
           ((read:(?143850,?143854)component->?143850->?143854)
            ((c1:(?143850,?143853)component) :>
             (c2:(?143853,?143854)component))
           (s:?143850))
           (s:?143850) =
           (s:?143850)) /\
      (!(y:?143854) (z:?143854) (s:?143850).
           (write:(?143850,?143854)component->?143854->?143850->?143850)
           ((c1:(?143850,?143853)component) :>
            (c2:(?143853,?143854)component))
           (z:?143854)
           ((write:(?143850,?143854)component->?143854->?143850->?143850)
            ((c1:(?143850,?143853)component) :>
             (c2:(?143853,?143854)component))
            (y:?143854)
           (s:?143850)) =
           (write:(?143850,?143854)component->?143854->?143850->?143850)
           ((c1:(?143850,?143853)component) :>
            (c2:(?143853,?143854)component))
           (z:?143854)
           (s:?143850)) [9] by MIZ3_HOL_BRANCHES [] 1 (STRIP_TAC),2;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [strongly_valid_component]),9;
|miz}));;

let STRONGLY_VALID_COMPONENT_ENTIRETY = Miz3_inline.prove
 (`strongly_valid_component entirety`,
  ("@binding:Library/components.ml:232:4:STRONGLY_VALID_COMPONENT_ENTIRETY:0", {miz|(strongly_valid_component:(?143867,?143867)component->bool)
(entirety:(?143867,?143867)component) [1] by REWRITE_TAC [strongly_valid_component; READ_ENTIRETY; WRITE_ENTIRETY];
|miz}));;

add_strongly_valid_component_thms [STRONGLY_VALID_COMPONENT_ENTIRETY];;

(* ------------------------------------------------------------------------- *)
(* And likewise a version of that allowing write truncation.                 *)
(* ------------------------------------------------------------------------- *)

let extensionally_valid_component = define
 `extensionally_valid_component (c:(S,A)component) <=>
        (?f. !y s. read c (write c y s) = f y) /\
        (!s. write c (read c s) s = s) /\
        (!y z s. write c z (write c y s) = write c z s)`;;

let STRONGLY_VALID_IMP_EXTENSIONALLY_VALID_COMPONENT = Miz3_inline.prove
 (`!c:(S,V)component.
        strongly_valid_component c ==> extensionally_valid_component c`,
  ("@binding:Library/components.ml:248:4:STRONGLY_VALID_IMP_EXTENSIONALLY_VALID_COMPONENT:0", {miz|!(c:(S,V)component).
    (strongly_valid_component:(S,V)component->bool) (c:(S,V)component)
    ==> (extensionally_valid_component:(S,V)component->bool)
        (c:(S,V)component) [1]
proof
  !(c:(S,V)component).
      (!(y:V) (z:V) (s:S).
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
           (s:S)) =
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           (s:S))
      ==> (!(s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component)
               ((read:(S,V)component->S->V) (c:(S,V)component) (s:S))
               (s:S) =
               (s:S))
      ==> (!(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V))
      ==> (?(f:V->V).
               !(y:V) (s:S).
                   (read:(S,V)component->S->V) (c:(S,V)component)
                   ((write:(S,V)component->V->S->S) (c:(S,V)component)
                    (y:V)
                   (s:S)) =
                   (f:V->V) (y:V)) [2]
  proof
    let c be (S,V)component;
    assume !(y:V) (z:V) (s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               (s:S) [3];
    assume !(s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component)
               ((read:(S,V)component->S->V) (c:(S,V)component) (s:S))
               (s:S) =
               (s:S) [4];
    assume !(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V) [5];
    !(y:V). (y:V) = (\(x:V). (x:V)) (y:V) [6]
      by MIZ3_HOL_RAW (fun () -> MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC [])),5,4,3;
    ?(f:V->V). !(y:V). (y:V) = (f:V->V) (y:V) [7]
      by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (EXISTS_TAC (parse_term "\\x:V. x")),5,4,3,6;
  qed by MIZ3_HOL_BRANCHES [""; ""; ""] 1 (ASM_REWRITE_TAC []),5,4,3,7;
  !(c:(S,V)component) (s:S).
      (!(y:V) (z:V) (s:S).
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
           (s:S)) =
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           (s:S))
      ==> (!(s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component)
               ((read:(S,V)component->S->V) (c:(S,V)component) (s:S))
               (s:S) =
               (s:S))
      ==> (!(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V))
      ==> (write:(S,V)component->V->S->S) (c:(S,V)component)
          ((read:(S,V)component->S->V) (c:(S,V)component) (s:S))
          (s:S) =
          (s:S) [8]
  proof
    let c be (S,V)component;
    let s be S;
    assume !(y:V) (z:V) (s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               (s:S) [9];
    assume !(s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component)
               ((read:(S,V)component->S->V) (c:(S,V)component) (s:S))
               (s:S) =
               (s:S) [10];
    assume !(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V) [11];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),11,10,9;
  !(y:V) (z:V) (c:(S,V)component) (s:S).
      (!(y:V) (z:V) (s:S).
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
           (s:S)) =
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           (s:S))
      ==> (!(s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component)
               ((read:(S,V)component->S->V) (c:(S,V)component) (s:S))
               (s:S) =
               (s:S))
      ==> (!(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V))
      ==> (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
          ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
          (s:S)) =
          (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
          (s:S) [12]
  proof
    let y z be V;
    let c be (S,V)component;
    let s be S;
    assume !(y:V) (z:V) (s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               (s:S) [13];
    assume !(s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component)
               ((read:(S,V)component->S->V) (c:(S,V)component) (s:S))
               (s:S) =
               (s:S) [14];
    assume !(y:V) (s:S).
               (read:(S,V)component->S->V) (c:(S,V)component)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (y:V) [15];
  qed by MIZ3_HOL_CONTEXT [""; ""; ""] (ASM_REWRITE_TAC []),15,14,13;
  !(c:(S,V)component).
      (!(y:V) (s:S).
           (read:(S,V)component->S->V) (c:(S,V)component)
           ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
           (s:S)) =
           (y:V)) /\
      (!(s:S).
           (write:(S,V)component->V->S->S) (c:(S,V)component)
           ((read:(S,V)component->S->V) (c:(S,V)component) (s:S))
           (s:S) =
           (s:S)) /\
      (!(y:V) (z:V) (s:S).
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           ((write:(S,V)component->V->S->S) (c:(S,V)component) (y:V)
           (s:S)) =
           (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
           (s:S))
      ==> (?(f:V->V).
               !(y:V) (s:S).
                   (read:(S,V)component->S->V) (c:(S,V)component)
                   ((write:(S,V)component->V->S->S) (c:(S,V)component)
                    (y:V)
                   (s:S)) =
                   (f:V->V) (y:V)) /\
          (!(s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component)
               ((read:(S,V)component->S->V) (c:(S,V)component) (s:S))
               (s:S) =
               (s:S)) /\
          (!(y:V) (z:V) (s:S).
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               ((write:(S,V)component->V->S->S) (c:(S,V)component)
                (y:V)
               (s:S)) =
               (write:(S,V)component->V->S->S) (c:(S,V)component) (z:V)
               (s:S)) [16]
    by MIZ3_HOL_BRANCHES [] 3 (REPEAT STRIP_TAC),2,8,12;
qed
  by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [extensionally_valid_component; strongly_valid_component]),16;
|miz}));;

let EXTENSIONALLY_VALID_COMPONENT_ENTIRETY = Miz3_inline.prove
 (`extensionally_valid_component entirety`,
  ("@binding:Library/components.ml:255:4:EXTENSIONALLY_VALID_COMPONENT_ENTIRETY:0", {miz|(extensionally_valid_component:(?143967,?143967)component->bool)
(entirety:(?143967,?143967)component) [1] by SIMP_TAC
  [STRONGLY_VALID_COMPONENT_ENTIRETY;
  STRONGLY_VALID_IMP_EXTENSIONALLY_VALID_COMPONENT];
|miz}));;

add_extensionally_valid_component_thms
  [EXTENSIONALLY_VALID_COMPONENT_ENTIRETY];;

(* ------------------------------------------------------------------------- *)
(* General independence/orthogonality of state components.                   *)
(* ------------------------------------------------------------------------- *)

let orthogonal_components = define
 `orthogonal_components sc1 sc2 <=>
        (!y z s. write sc1 y (write sc2 z s) =
                 write sc2 z (write sc1 y s)) /\
        (!y s. read sc2 (write sc1 y s) = read sc2 s) /\
        (!z s. read sc1 (write sc2 z s) = read sc1 s)`;;

let ORTHOGONAL_COMPONENTS_SYM = Miz3_inline.prove
 (`!sc1 sc2. orthogonal_components sc1 sc2 <=> orthogonal_components sc2 sc1`,
  ("@binding:Library/components.ml:274:4:ORTHOGONAL_COMPONENTS_SYM:0", {miz|!(sc1:(?144074,?144073)component) (sc2:(?144074,?144075)component).
    (orthogonal_components:(?144074,?144073)component->(?144074,?144075)component->bool)
    (sc1:(?144074,?144073)component)
    (sc2:(?144074,?144075)component) =
    (orthogonal_components:(?144074,?144075)component->(?144074,?144073)component->bool)
    (sc2:(?144074,?144075)component)
    (sc1:(?144074,?144073)component) [1]
proof
  !(sc1:(?144074,?144073)component) (sc2:(?144074,?144075)component).
      ((!(y:?144073) (z:?144075) (s:?144074).
            (write:(?144074,?144073)component->?144073->?144074->?144074)
            (sc1:(?144074,?144073)component)
            (y:?144073)
            ((write:(?144074,?144075)component->?144075->?144074->?144074)
             (sc2:(?144074,?144075)component)
             (z:?144075)
            (s:?144074)) =
            (write:(?144074,?144075)component->?144075->?144074->?144074)
            (sc2:(?144074,?144075)component)
            (z:?144075)
            ((write:(?144074,?144073)component->?144073->?144074->?144074)
             (sc1:(?144074,?144073)component)
             (y:?144073)
            (s:?144074))) /\
       (!(y:?144073) (s:?144074).
            (read:(?144074,?144075)component->?144074->?144075)
            (sc2:(?144074,?144075)component)
            ((write:(?144074,?144073)component->?144073->?144074->?144074)
             (sc1:(?144074,?144073)component)
             (y:?144073)
            (s:?144074)) =
            (read:(?144074,?144075)component->?144074->?144075)
            (sc2:(?144074,?144075)component)
            (s:?144074)) /\
       (!(z:?144075) (s:?144074).
            (read:(?144074,?144073)component->?144074->?144073)
            (sc1:(?144074,?144073)component)
            ((write:(?144074,?144075)component->?144075->?144074->?144074)
             (sc2:(?144074,?144075)component)
             (z:?144075)
            (s:?144074)) =
            (read:(?144074,?144073)component->?144074->?144073)
            (sc1:(?144074,?144073)component)
            (s:?144074))) =
      ((!(y:?144075) (z:?144073) (s:?144074).
            (write:(?144074,?144075)component->?144075->?144074->?144074)
            (sc2:(?144074,?144075)component)
            (y:?144075)
            ((write:(?144074,?144073)component->?144073->?144074->?144074)
             (sc1:(?144074,?144073)component)
             (z:?144073)
            (s:?144074)) =
            (write:(?144074,?144073)component->?144073->?144074->?144074)
            (sc1:(?144074,?144073)component)
            (z:?144073)
            ((write:(?144074,?144075)component->?144075->?144074->?144074)
             (sc2:(?144074,?144075)component)
             (y:?144075)
            (s:?144074))) /\
       (!(y:?144075) (s:?144074).
            (read:(?144074,?144073)component->?144074->?144073)
            (sc1:(?144074,?144073)component)
            ((write:(?144074,?144075)component->?144075->?144074->?144074)
             (sc2:(?144074,?144075)component)
             (y:?144075)
            (s:?144074)) =
            (read:(?144074,?144073)component->?144074->?144073)
            (sc1:(?144074,?144073)component)
            (s:?144074)) /\
       (!(z:?144073) (s:?144074).
            (read:(?144074,?144075)component->?144074->?144075)
            (sc2:(?144074,?144075)component)
            ((write:(?144074,?144073)component->?144073->?144074->?144074)
             (sc1:(?144074,?144073)component)
             (z:?144073)
            (s:?144074)) =
            (read:(?144074,?144075)component->?144074->?144075)
            (sc2:(?144074,?144075)component)
            (s:?144074))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [orthogonal_components]),2;
|miz}));;
