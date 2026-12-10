(* ========================================================================= *)
(* Decision procedure for the provability logic GL.                          *)
(*                                                                           *)
(* (c) Copyright, Marco Maggesi, Cosimo Perini Brogi 2020-2022.              *)
(* ========================================================================= *)

(* ------------------------------------------------------------------------- *)
(* Lemmata.                                                                  *)
(* ------------------------------------------------------------------------- *)

let HOLDS_NNFC_UNFOLD = Miz3_inline.prove
 (`(!V w:W. ~holds (W,R) V False w) /\
   (!V w. holds (W,R) V True w) /\
   (!V s w. holds (W,R) V (Atom s) w <=> V s w) /\
   (!V p w. holds (W,R) V (Not p) w <=> ~holds (W,R) V p w) /\
   (!p V q w.
      holds (W,R) V (p && q) w <=> holds (W,R) V p w /\ holds (W,R) V q w) /\
   (!p V q w.
      holds (W,R) V (p || q) w <=> holds (W,R) V p w \/ holds (W,R) V q w) /\
   (!p V q w.
      holds (W,R) V (p --> q) w <=>
      ~holds (W,R) V p w \/ holds (W,R) V q w) /\
   (!p V q w.
      holds (W,R) V (p <-> q) w <=>
      (holds (W,R) V p w \/ ~holds (W,R) V q w) /\
      (~holds (W,R) V p w \/ holds (W,R) V q w))`,
  ("@binding:GL/decid.ml:11:4:HOLDS_NNFC_UNFOLD:0", {miz|parameter W be W->bool;
parameter R be W->W->bool;
(!(V:(char)list->W->bool) (w:W).
     ~(holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
      ((W:W->bool),(R:W->W->bool))
      (V:(char)list->W->bool)
      (False:form)
      (w:W)) /\
(!(V:(char)list->W->bool) (w:W).
     (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
     ((W:W->bool),(R:W->W->bool))
     (V:(char)list->W->bool)
     (True:form)
     (w:W)) /\
(!(V:(char)list->W->bool) (s:(char)list) (w:W).
     (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
     ((W:W->bool),(R:W->W->bool))
     (V:(char)list->W->bool)
     ((Atom:(char)list->form) (s:(char)list))
     (w:W) =
     (V:(char)list->W->bool) (s:(char)list) (w:W)) /\
(!(V:(char)list->W->bool) (p:form) (w:W).
     (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
     ((W:W->bool),(R:W->W->bool))
     (V:(char)list->W->bool)
     (Not (p:form))
     (w:W) =
     ~(holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
      ((W:W->bool),(R:W->W->bool))
      (V:(char)list->W->bool)
      (p:form)
      (w:W)) /\
(!(p:form) (V:(char)list->W->bool) (q:form) (w:W).
     (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
     ((W:W->bool),(R:W->W->bool))
     (V:(char)list->W->bool)
     ((p:form) && (q:form))
     (w:W) =
     ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
      ((W:W->bool),(R:W->W->bool))
      (V:(char)list->W->bool)
      (p:form)
      (w:W) /\
      (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
      ((W:W->bool),(R:W->W->bool))
      (V:(char)list->W->bool)
      (q:form)
      (w:W))) /\
(!(p:form) (V:(char)list->W->bool) (q:form) (w:W).
     (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
     ((W:W->bool),(R:W->W->bool))
     (V:(char)list->W->bool)
     ((p:form) || (q:form))
     (w:W) =
     ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
      ((W:W->bool),(R:W->W->bool))
      (V:(char)list->W->bool)
      (p:form)
      (w:W) \/
      (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
      ((W:W->bool),(R:W->W->bool))
      (V:(char)list->W->bool)
      (q:form)
      (w:W))) /\
(!(p:form) (V:(char)list->W->bool) (q:form) (w:W).
     (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
     ((W:W->bool),(R:W->W->bool))
     (V:(char)list->W->bool)
     ((p:form) --> (q:form))
     (w:W) =
     (~(holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
       ((W:W->bool),(R:W->W->bool))
       (V:(char)list->W->bool)
       (p:form)
       (w:W) \/
      (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
      ((W:W->bool),(R:W->W->bool))
      (V:(char)list->W->bool)
      (q:form)
      (w:W))) /\
(!(p:form) (V:(char)list->W->bool) (q:form) (w:W).
     (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
     ((W:W->bool),(R:W->W->bool))
     (V:(char)list->W->bool)
     ((p:form) <-> (q:form))
     (w:W) =
     (((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
       ((W:W->bool),(R:W->W->bool))
       (V:(char)list->W->bool)
       (p:form)
       (w:W) \/
       ~(holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
        ((W:W->bool),(R:W->W->bool))
        (V:(char)list->W->bool)
        (q:form)
        (w:W)) /\
      (~(holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
        ((W:W->bool),(R:W->W->bool))
        (V:(char)list->W->bool)
        (p:form)
        (w:W) \/
       (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
       ((W:W->bool),(R:W->W->bool))
       (V:(char)list->W->bool)
       (q:form)
       (w:W)))) [1]
proof
  (!(p:form) (V:(char)list->W->bool) (q:form) (w:W).
       ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
        ((W:W->bool),(R:W->W->bool))
        (V:(char)list->W->bool)
        (p:form)
        (w:W)
        ==> (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
            ((W:W->bool),(R:W->W->bool))
            (V:(char)list->W->bool)
            (q:form)
            (w:W)) =
       (~(holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
         ((W:W->bool),(R:W->W->bool))
         (V:(char)list->W->bool)
         (p:form)
         (w:W) \/
        (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
        ((W:W->bool),(R:W->W->bool))
        (V:(char)list->W->bool)
        (q:form)
        (w:W))) /\
  (!(p:form) (V:(char)list->W->bool) (q:form) (w:W).
       ((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
        ((W:W->bool),(R:W->W->bool))
        (V:(char)list->W->bool)
        (p:form)
        (w:W) =
        (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
        ((W:W->bool),(R:W->W->bool))
        (V:(char)list->W->bool)
        (q:form)
        (w:W)) =
       (((holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
         ((W:W->bool),(R:W->W->bool))
         (V:(char)list->W->bool)
         (p:form)
         (w:W) \/
         ~(holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
          ((W:W->bool),(R:W->W->bool))
          (V:(char)list->W->bool)
          (q:form)
          (w:W)) /\
        (~(holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
          ((W:W->bool),(R:W->W->bool))
          (V:(char)list->W->bool)
          (p:form)
          (w:W) \/
         (holds:(W->bool)#(W->W->bool)->((char)list->W->bool)->form->W->bool)
         ((W:W->bool),(R:W->W->bool))
         (V:(char)list->W->bool)
         (q:form)
         (w:W)))) [2] by MESON_TAC [];
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [holds]),2;
|miz}));;

let COMPLETENESS_NUM =
  (Miz3_inline.theorem "@binding:GL/decid.ml:29:4:COMPLETENESS_NUM:0" {miz|!(p:form).
    (!(W:num->bool) (R:num->num->bool) (V:(char)list->num->bool) 
         (w:num).
         (!(x:num) (y:num) (z:num).
              (R:num->num->bool) (y:num) (z:num)
              ==> (R:num->num->bool) (x:num) (y:num)
              ==> (R:num->num->bool) (x:num) (z:num)) /\
         (!(p:form) (w:num).
              (w:num) IN (W:num->bool) /\
              (!(y:num).
                   (y:num) IN (W:num->bool) /\
                   (R:num->num->bool) (w:num) (y:num) /\
                   (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((W:num->bool),(R:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (y:num)
                   ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                       ((W:num->bool),(R:num->num->bool))
                       (V:(char)list->num->bool)
                       (p:form)
                       (y:num))
              ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                  ((W:num->bool),(R:num->num->bool))
                  (V:(char)list->num->bool)
                  (Box (p:form))
                  (w:num)) /\
         (!(Q:bool) (p:form) (w:num).
              (w:num) IN (W:num->bool) /\
              (!(y:num).
                   (y:num) IN (W:num->bool) /\
                   (R:num->num->bool) (w:num) (y:num) /\
                   (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((W:num->bool),(R:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (y:num)
                   ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                       ((W:num->bool),(R:num->num->bool))
                       (V:(char)list->num->bool)
                       (p:form)
                       (y:num) \/
                       (Q:bool))
              ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                  ((W:num->bool),(R:num->num->bool))
                  (V:(char)list->num->bool)
                  (Box (p:form))
                  (w:num) \/
                  (Q:bool)) /\
         (!(w:num) (w':num).
              (R:num->num->bool) (w:num) (w':num)
              ==> (!(p:form).
                       (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                       ((W:num->bool),(R:num->num->bool))
                       (V:(char)list->num->bool)
                       (Box (p:form))
                       (w:num)
                       ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                           ((W:num->bool),(R:num->num->bool))
                           (V:(char)list->num->bool)
                           (p:form)
                           (w':num))) /\
         (!(p:form) (w:num).
              (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
              ((W:num->bool),(R:num->num->bool))
              (V:(char)list->num->bool)
              (Box (p:form))
              (w:num)
              ==> (!(w':num).
                       (R:num->num->bool) (w:num) (w':num)
                       ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                           ((W:num->bool),(R:num->num->bool))
                           (V:(char)list->num->bool)
                           (p:form)
                           (w':num))) /\
         (w:num) IN (W:num->bool)
         ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
             ((W:num->bool),(R:num->num->bool))
             (V:(char)list->num->bool)
             (p:form)
             (w:num))
    ==> (|-- :form->bool) (p:form) [1]
proof
  let p be form;
  (!(W:num->bool) (R:num->num->bool) (V:(char)list->num->bool) 
       (w:num).
       (!(x:num) (y:num) (z:num).
            (R:num->num->bool) (y:num) (z:num) /\
            (R:num->num->bool) (x:num) (y:num)
            ==> (R:num->num->bool) (x:num) (z:num)) /\
       (!(p:form) (w:num).
            (w:num) IN (W:num->bool) /\
            (!(y:num).
                 (y:num) IN (W:num->bool) /\
                 (R:num->num->bool) (w:num) (y:num) /\
                 (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                 ((W:num->bool),(R:num->num->bool))
                 (V:(char)list->num->bool)
                 (Box (p:form))
                 (y:num)
                 ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                     ((W:num->bool),(R:num->num->bool))
                     (V:(char)list->num->bool)
                     (p:form)
                     (y:num))
            ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                ((W:num->bool),(R:num->num->bool))
                (V:(char)list->num->bool)
                (Box (p:form))
                (w:num)) /\
       (!(Q:bool) (p:form) (w:num).
            (w:num) IN (W:num->bool) /\
            (!(y:num).
                 (y:num) IN (W:num->bool) /\
                 (R:num->num->bool) (w:num) (y:num) /\
                 (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                 ((W:num->bool),(R:num->num->bool))
                 (V:(char)list->num->bool)
                 (Box (p:form))
                 (y:num)
                 ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                     ((W:num->bool),(R:num->num->bool))
                     (V:(char)list->num->bool)
                     (p:form)
                     (y:num) \/
                     (Q:bool))
            ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                ((W:num->bool),(R:num->num->bool))
                (V:(char)list->num->bool)
                (Box (p:form))
                (w:num) \/
                (Q:bool)) /\
       (!(w:num) (w':num).
            (R:num->num->bool) (w:num) (w':num)
            ==> (!(p:form).
                     (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                     ((W:num->bool),(R:num->num->bool))
                     (V:(char)list->num->bool)
                     (Box (p:form))
                     (w:num)
                     ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                         ((W:num->bool),(R:num->num->bool))
                         (V:(char)list->num->bool)
                         (p:form)
                         (w':num))) /\
       (!(p:form) (w:num).
            (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
            ((W:num->bool),(R:num->num->bool))
            (V:(char)list->num->bool)
            (Box (p:form))
            (w:num)
            ==> (!(w':num).
                     (R:num->num->bool) (w:num) (w':num)
                     ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                         ((W:num->bool),(R:num->num->bool))
                         (V:(char)list->num->bool)
                         (p:form)
                         (w':num))) /\
       (w:num) IN (W:num->bool)
       ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
           ((W:num->bool),(R:num->num->bool))
           (V:(char)list->num->bool)
           (p:form)
           (w:num))
  ==> (|-- :form->bool) (p:form) [2]
  proof
    assume !(W:num->bool) (R:num->num->bool) (V:(char)list->num->bool) 
               (w:num).
               (!(x:num) (y:num) (z:num).
                    (R:num->num->bool) (y:num) (z:num) /\
                    (R:num->num->bool) (x:num) (y:num)
                    ==> (R:num->num->bool) (x:num) (z:num)) /\
               (!(p:form) (w:num).
                    (w:num) IN (W:num->bool) /\
                    (!(y:num).
                         (y:num) IN (W:num->bool) /\
                         (R:num->num->bool) (w:num) (y:num) /\
                         (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                         ((W:num->bool),(R:num->num->bool))
                         (V:(char)list->num->bool)
                         (Box (p:form))
                         (y:num)
                         ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                             ((W:num->bool),(R:num->num->bool))
                             (V:(char)list->num->bool)
                             (p:form)
                             (y:num))
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((W:num->bool),(R:num->num->bool))
                        (V:(char)list->num->bool)
                        (Box (p:form))
                        (w:num)) /\
               (!(Q:bool) (p:form) (w:num).
                    (w:num) IN (W:num->bool) /\
                    (!(y:num).
                         (y:num) IN (W:num->bool) /\
                         (R:num->num->bool) (w:num) (y:num) /\
                         (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                         ((W:num->bool),(R:num->num->bool))
                         (V:(char)list->num->bool)
                         (Box (p:form))
                         (y:num)
                         ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                             ((W:num->bool),(R:num->num->bool))
                             (V:(char)list->num->bool)
                             (p:form)
                             (y:num) \/
                             (Q:bool))
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((W:num->bool),(R:num->num->bool))
                        (V:(char)list->num->bool)
                        (Box (p:form))
                        (w:num) \/
                        (Q:bool)) /\
               (!(w:num) (w':num).
                    (R:num->num->bool) (w:num) (w':num)
                    ==> (!(p:form).
                             (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                             ((W:num->bool),(R:num->num->bool))
                             (V:(char)list->num->bool)
                             (Box (p:form))
                             (w:num)
                             ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                                 ((W:num->bool),(R:num->num->bool))
                                 (V:(char)list->num->bool)
                                 (p:form)
                                 (w':num))) /\
               (!(p:form) (w:num).
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((W:num->bool),(R:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (w:num)
                    ==> (!(w':num).
                             (R:num->num->bool) (w:num) (w':num)
                             ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                                 ((W:num->bool),(R:num->num->bool))
                                 (V:(char)list->num->bool)
                                 (p:form)
                                 (w':num))) /\
               (w:num) IN (W:num->bool)
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((W:num->bool),(R:num->num->bool))
                   (V:(char)list->num->bool)
                   (p:form)
                   (w:num) [3];
    !(p1:num->bool) (p2:num->num->bool).
        (ITF:(num->bool)#(num->num->bool)->bool)
        ((p1:num->bool),(p2:num->num->bool))
        ==> (!(V:(char)list->num->bool) (w:num).
                 (w:num) IN (p1:num->bool)
                 ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                     ((p1:num->bool),(p2:num->num->bool))
                     (V:(char)list->num->bool)
                     (p:form)
                     (w:num)) [4]
    proof
      let p1 be num->bool;
      let p2 be num->num->bool;
      (ITF:(num->bool)#(num->num->bool)->bool)
      ((p1:num->bool),(p2:num->num->bool))
      ==> (!(V:(char)list->num->bool) (w:num).
               (w:num) IN (p1:num->bool)
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (p:form)
                   (w:num)) [5]
      proof
        assume (ITF:(num->bool)#(num->num->bool)->bool)
               ((p1:num->bool),(p2:num->num->bool)) [6];
        !(V:(char)list->num->bool) (w:num).
            (w:num) IN (p1:num->bool)
            ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                ((p1:num->bool),(p2:num->num->bool))
                (V:(char)list->num->bool)
                (p:form)
                (w:num) [7]
        proof
          let V be (char)list->num->bool;
          let w be num;
          assume (w:num) IN (p1:num->bool) [8];
          !(x:num) (y:num) (z:num).
              (p2:num->num->bool) (y:num) (z:num) /\
              (p2:num->num->bool) (x:num) (y:num)
              ==> (p2:num->num->bool) (x:num) (z:num) [9]
            by MIZ3_HOL_CONTEXT ["itf"; ""] (ASM_MESON_TAC [ITF]),6,8;
          !(p:form) (w':num).
              (!(y:num).
                   (y:num) IN (p1:num->bool) /\
                   (p2:num->num->bool) (w':num) (y:num) /\
                   (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (y:num)
                   ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                       ((p1:num->bool),(p2:num->num->bool))
                       (V:(char)list->num->bool)
                       (p:form)
                       (y:num))
              ==> (w':num) IN (p1:num->bool)
              ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                  ((p1:num->bool),(p2:num->num->bool))
                  (V:(char)list->num->bool)
                  (Box (p:form))
                  (w':num) [10]
          proof
            let p be form;
            let w' be num;
            assume !(y:num).
                       (y:num) IN (p1:num->bool) /\
                       (p2:num->num->bool) (w':num) (y:num) /\
                       (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                       ((p1:num->bool),(p2:num->num->bool))
                       (V:(char)list->num->bool)
                       (Box (p:form))
                       (y:num)
                       ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                           ((p1:num->bool),(p2:num->num->bool))
                           (V:(char)list->num->bool)
                           (p:form)
                           (y:num) [11];
            assume (w':num) IN (p1:num->bool) [12];
            !(y:num).
                (y:num) IN (p1:num->bool) /\
                (p2:num->num->bool) (w':num) (y:num)
                ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (y:num)
                ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (p:form)
                    (y:num) [13]
              by MIZ3_HOL_CONTEXT ["itf"; ""; ""; ""] (ASM_MESON_TAC []),6,8,12,11;
            !(y:num).
                (y:num) IN (p1:num->bool) /\
                (p2:num->num->bool) (w':num) (y:num)
                ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form) --> (p:form))
                    (y:num) [14]
              by MIZ3_HOL_BRANCHES ["itf"; ""; ""; ""] 1 (ONCE_REWRITE_TAC [holds]),6,8,12,11,13;
          qed
            by MIZ3_HOL_BRANCHES ["itf"; ""; ""; ""] 1 (exec_tactic "let HOLDS_BOX_EQ =\n  prove\n    ((parse_term\n        \"!W R p w:A.\\n       ITF (W,R) /\\\\ w IN W\\n       ==> (holds (W,R) V (Box p) w <=>\\n            (!y. y IN W /\\\\ R w y ==> holds (W,R) V (Box p --> p) y))\"),\n      (then_\n         (then_\n            (then_\n               (then_\n                  (then_\n                     (then_\n                        (thenl_\n                           (then_\n                              (thenl_\n                                 (then_\n                                    (then_ (INTRO_TAC \"!W R p w; WR w\")\n                                       (REWRITE_TAC [holds])) EQ_TAC)\n                                 [MESON_TAC []; ALL_TAC])\n                              (CLAIM_TAC \"tnt\"\n                                 (parse_term \"TRANSNT(W:A->bool,R)\")))\n                           [then_ (MATCH_MP_TAC ITF_NT) (ASM_REWRITE_TAC []);\n                           ALL_TAC]) (REPEAT STRIP_TAC))\n                     (MATCH_MP_TAC\n                        (REWRITE_RULE\n                           [holds_in; holds; RIGHT_IMP_FORALL_THM; IMP_IMP]\n                           TRANSNT_IMP_LOB))) (EXISTS_TAC (parse_term \"w:A\")))\n               (HYP_TAC \"tnt\" (REWRITE_RULE [TRANSNT]))) (ASM_REWRITE_TAC []))\n         (ASM_MESON_TAC []))) in\nASM_SIMP_TAC [HOLDS_BOX_EQ]"),6,8,12,11,14;
          !(p:form) (w:num).
              (w:num) IN (p1:num->bool) /\
              (!(y:num).
                   (y:num) IN (p1:num->bool) /\
                   (p2:num->num->bool) (w:num) (y:num) /\
                   (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (y:num)
                   ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                       ((p1:num->bool),(p2:num->num->bool))
                       (V:(char)list->num->bool)
                       (p:form)
                       (y:num))
              ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                  ((p1:num->bool),(p2:num->num->bool))
                  (V:(char)list->num->bool)
                  (Box (p:form))
                  (w:num) [15]
            by MIZ3_HOL_BRANCHES ["itf"; ""] 1 (REPEAT STRIP_TAC),6,8,10;
          (!(p:form) (w:num).
               (w:num) IN (p1:num->bool) /\
               (!(y:num).
                    (y:num) IN (p1:num->bool) /\
                    (p2:num->num->bool) (w:num) (y:num) /\
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (y:num)
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (p:form)
                        (y:num))
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (w:num))
          ==> (!(Q:bool) (p:form) (w:num).
                   (w:num) IN (p1:num->bool) /\
                   (!(y:num).
                        (y:num) IN (p1:num->bool) /\
                        (p2:num->num->bool) (w:num) (y:num) /\
                        (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (Box (p:form))
                        (y:num)
                        ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                            ((p1:num->bool),(p2:num->num->bool))
                            (V:(char)list->num->bool)
                            (p:form)
                            (y:num) \/
                            (Q:bool))
                   ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                       ((p1:num->bool),(p2:num->num->bool))
                       (V:(char)list->num->bool)
                       (Box (p:form))
                       (w:num) \/
                       (Q:bool)) /\
              (!(w:num) (w':num).
                   (p2:num->num->bool) (w:num) (w':num)
                   ==> (!(p:form).
                            (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                            ((p1:num->bool),(p2:num->num->bool))
                            (V:(char)list->num->bool)
                            (Box (p:form))
                            (w:num)
                            ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                                ((p1:num->bool),(p2:num->num->bool))
                                (V:(char)list->num->bool)
                                (p:form)
                                (w':num))) /\
              (!(p:form) (w:num).
                   (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (w:num)
                   ==> (!(w':num).
                            (p2:num->num->bool) (w:num) (w':num)
                            ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                                ((p1:num->bool),(p2:num->num->bool))
                                (V:(char)list->num->bool)
                                (p:form)
                                (w':num))) [16]
          proof
            assume !(p:form) (w:num).
                       (w:num) IN (p1:num->bool) /\
                       (!(y:num).
                            (y:num) IN (p1:num->bool) /\
                            (p2:num->num->bool) (w:num) (y:num) /\
                            (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                            ((p1:num->bool),(p2:num->num->bool))
                            (V:(char)list->num->bool)
                            (Box (p:form))
                            (y:num)
                            ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                                ((p1:num->bool),(p2:num->num->bool))
                                (V:(char)list->num->bool)
                                (p:form)
                                (y:num))
                       ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                           ((p1:num->bool),(p2:num->num->bool))
                           (V:(char)list->num->bool)
                           (Box (p:form))
                           (w:num) [17];
            (!(p:form) (w:num).
                 (w:num) IN (p1:num->bool) /\
                 (!(y:num).
                      (y:num) IN (p1:num->bool) /\
                      (p2:num->num->bool) (w:num) (y:num) /\
                      (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                      ((p1:num->bool),(p2:num->num->bool))
                      (V:(char)list->num->bool)
                      (Box (p:form))
                      (y:num)
                      ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                          ((p1:num->bool),(p2:num->num->bool))
                          (V:(char)list->num->bool)
                          (p:form)
                          (y:num))
                 ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                     ((p1:num->bool),(p2:num->num->bool))
                     (V:(char)list->num->bool)
                     (Box (p:form))
                     (w:num))
            ==> (!(Q:bool) (p:form) (w:num).
                     (w:num) IN (p1:num->bool) /\
                     (!(y:num).
                          (y:num) IN (p1:num->bool) /\
                          (p2:num->num->bool) (w:num) (y:num) /\
                          (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                          ((p1:num->bool),(p2:num->num->bool))
                          (V:(char)list->num->bool)
                          (Box (p:form))
                          (y:num)
                          ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                              ((p1:num->bool),(p2:num->num->bool))
                              (V:(char)list->num->bool)
                              (p:form)
                              (y:num) \/
                              (Q:bool))
                     ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                         ((p1:num->bool),(p2:num->num->bool))
                         (V:(char)list->num->bool)
                         (Box (p:form))
                         (w:num) \/
                         (Q:bool)) [18]
              by MIZ3_HOL_CONTEXT ["itf"; ""] (MESON_TAC []),6,8;
            !(Q:bool) (p:form) (w:num).
                (w:num) IN (p1:num->bool) /\
                (!(y:num).
                     (y:num) IN (p1:num->bool) /\
                     (p2:num->num->bool) (w:num) (y:num) /\
                     (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                     ((p1:num->bool),(p2:num->num->bool))
                     (V:(char)list->num->bool)
                     (Box (p:form))
                     (y:num)
                     ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                         ((p1:num->bool),(p2:num->num->bool))
                         (V:(char)list->num->bool)
                         (p:form)
                         (y:num) \/
                         (Q:bool))
                ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (w:num) \/
                    (Q:bool) [19]
              by MIZ3_HOL_BRANCHES ["itf"; ""; ""] 1 (POP_ASSUM MP_TAC),6,8,17,18;
            (!(w:num) (w':num).
                 (p2:num->num->bool) (w:num) (w':num)
                 ==> (!(p:form).
                          (!(w':num).
                               (w':num) IN (p1:num->bool) /\
                               (p2:num->num->bool) (w:num) (w':num)
                               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                                   ((p1:num->bool),(p2:num->num->bool))
                                   (V:(char)list->num->bool)
                                   (p:form)
                                   (w':num))
                          ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                              ((p1:num->bool),(p2:num->num->bool))
                              (V:(char)list->num->bool)
                              (p:form)
                              (w':num))) /\
            (!(p:form) (w:num).
                 (!(w':num).
                      (w':num) IN (p1:num->bool) /\
                      (p2:num->num->bool) (w:num) (w':num)
                      ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                          ((p1:num->bool),(p2:num->num->bool))
                          (V:(char)list->num->bool)
                          (p:form)
                          (w':num))
                 ==> (!(w':num).
                          (p2:num->num->bool) (w:num) (w':num)
                          ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                              ((p1:num->bool),(p2:num->num->bool))
                              (V:(char)list->num->bool)
                              (p:form)
                              (w':num))) [20]
              by MIZ3_HOL_CONTEXT ["itf"; ""; ""] (ASM_MESON_TAC [ITF]),6,8,17;
            (!(w:num) (w':num).
                 (p2:num->num->bool) (w:num) (w':num)
                 ==> (!(p:form).
                          (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                          ((p1:num->bool),(p2:num->num->bool))
                          (V:(char)list->num->bool)
                          (Box (p:form))
                          (w:num)
                          ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                              ((p1:num->bool),(p2:num->num->bool))
                              (V:(char)list->num->bool)
                              (p:form)
                              (w':num))) /\
            (!(p:form) (w:num).
                 (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                 ((p1:num->bool),(p2:num->num->bool))
                 (V:(char)list->num->bool)
                 (Box (p:form))
                 (w:num)
                 ==> (!(w':num).
                          (p2:num->num->bool) (w:num) (w':num)
                          ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                              ((p1:num->bool),(p2:num->num->bool))
                              (V:(char)list->num->bool)
                              (p:form)
                              (w':num))) [21]
              by MIZ3_HOL_BRANCHES ["itf"; ""; ""] 1 (ONCE_REWRITE_TAC [holds]),6,8,17,20;
          qed
            by MIZ3_HOL_BRANCHES ["itf"; ""; ""] 2 (CONJ_TAC),6,8,17,19,21;
          (!(p:form) (w:num).
               (w:num) IN (p1:num->bool) /\
               (!(y:num).
                    (y:num) IN (p1:num->bool) /\
                    (p2:num->num->bool) (w:num) (y:num) /\
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (y:num)
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (p:form)
                        (y:num))
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (w:num)) /\
          ((!(p:form) (w:num).
                (w:num) IN (p1:num->bool) /\
                (!(y:num).
                     (y:num) IN (p1:num->bool) /\
                     (p2:num->num->bool) (w:num) (y:num) /\
                     (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                     ((p1:num->bool),(p2:num->num->bool))
                     (V:(char)list->num->bool)
                     (Box (p:form))
                     (y:num)
                     ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                         ((p1:num->bool),(p2:num->num->bool))
                         (V:(char)list->num->bool)
                         (p:form)
                         (y:num))
                ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (w:num))
           ==> (!(Q:bool) (p:form) (w:num).
                    (w:num) IN (p1:num->bool) /\
                    (!(y:num).
                         (y:num) IN (p1:num->bool) /\
                         (p2:num->num->bool) (w:num) (y:num) /\
                         (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                         ((p1:num->bool),(p2:num->num->bool))
                         (V:(char)list->num->bool)
                         (Box (p:form))
                         (y:num)
                         ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                             ((p1:num->bool),(p2:num->num->bool))
                             (V:(char)list->num->bool)
                             (p:form)
                             (y:num) \/
                             (Q:bool))
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (Box (p:form))
                        (w:num) \/
                        (Q:bool)) /\
               (!(w:num) (w':num).
                    (p2:num->num->bool) (w:num) (w':num)
                    ==> (!(p:form).
                             (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                             ((p1:num->bool),(p2:num->num->bool))
                             (V:(char)list->num->bool)
                             (Box (p:form))
                             (w:num)
                             ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                                 ((p1:num->bool),(p2:num->num->bool))
                                 (V:(char)list->num->bool)
                                 (p:form)
                                 (w':num))) /\
               (!(p:form) (w:num).
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (w:num)
                    ==> (!(w':num).
                             (p2:num->num->bool) (w:num) (w':num)
                             ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                                 ((p1:num->bool),(p2:num->num->bool))
                                 (V:(char)list->num->bool)
                                 (p:form)
                                 (w':num)))) [22]
            by MIZ3_HOL_BRANCHES ["itf"; ""] 2 (CONJ_TAC),6,8,15,16;
          (!(p:form) (w:num).
               (w:num) IN (p1:num->bool) /\
               (!(y:num).
                    (y:num) IN (p1:num->bool) /\
                    (p2:num->num->bool) (w:num) (y:num) /\
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (y:num)
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (p:form)
                        (y:num))
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (w:num)) /\
          (!(Q:bool) (p:form) (w:num).
               (w:num) IN (p1:num->bool) /\
               (!(y:num).
                    (y:num) IN (p1:num->bool) /\
                    (p2:num->num->bool) (w:num) (y:num) /\
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (y:num)
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (p:form)
                        (y:num) \/
                        (Q:bool))
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (w:num) \/
                   (Q:bool)) /\
          (!(w:num) (w':num).
               (p2:num->num->bool) (w:num) (w':num)
               ==> (!(p:form).
                        (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (Box (p:form))
                        (w:num)
                        ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                            ((p1:num->bool),(p2:num->num->bool))
                            (V:(char)list->num->bool)
                            (p:form)
                            (w':num))) /\
          (!(p:form) (w:num).
               (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
               ((p1:num->bool),(p2:num->num->bool))
               (V:(char)list->num->bool)
               (Box (p:form))
               (w:num)
               ==> (!(w':num).
                        (p2:num->num->bool) (w:num) (w':num)
                        ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                            ((p1:num->bool),(p2:num->num->bool))
                            (V:(char)list->num->bool)
                            (p:form)
                            (w':num))) [23]
            by MIZ3_HOL_BRANCHES ["itf"; ""] 1 (MATCH_MP_TAC (MESON [] (parse_term "P /\\ (P ==> Q) ==> P /\\ Q"))),6,8,22;
          (!(x:num) (y:num) (z:num).
               (p2:num->num->bool) (y:num) (z:num) /\
               (p2:num->num->bool) (x:num) (y:num)
               ==> (p2:num->num->bool) (x:num) (z:num)) /\
          (!(p:form) (w:num).
               (w:num) IN (p1:num->bool) /\
               (!(y:num).
                    (y:num) IN (p1:num->bool) /\
                    (p2:num->num->bool) (w:num) (y:num) /\
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (y:num)
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (p:form)
                        (y:num))
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (w:num)) /\
          (!(Q:bool) (p:form) (w:num).
               (w:num) IN (p1:num->bool) /\
               (!(y:num).
                    (y:num) IN (p1:num->bool) /\
                    (p2:num->num->bool) (w:num) (y:num) /\
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (y:num)
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (p:form)
                        (y:num) \/
                        (Q:bool))
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (w:num) \/
                   (Q:bool)) /\
          (!(w:num) (w':num).
               (p2:num->num->bool) (w:num) (w':num)
               ==> (!(p:form).
                        (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (Box (p:form))
                        (w:num)
                        ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                            ((p1:num->bool),(p2:num->num->bool))
                            (V:(char)list->num->bool)
                            (p:form)
                            (w':num))) /\
          (!(p:form) (w:num).
               (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
               ((p1:num->bool),(p2:num->num->bool))
               (V:(char)list->num->bool)
               (Box (p:form))
               (w:num)
               ==> (!(w':num).
                        (p2:num->num->bool) (w:num) (w':num)
                        ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                            ((p1:num->bool),(p2:num->num->bool))
                            (V:(char)list->num->bool)
                            (p:form)
                            (w':num))) [24]
            by MIZ3_HOL_BRANCHES ["itf"; ""] 2 (CONJ_TAC),6,8,9,23;
          (!(x:num) (y:num) (z:num).
               (p2:num->num->bool) (y:num) (z:num) /\
               (p2:num->num->bool) (x:num) (y:num)
               ==> (p2:num->num->bool) (x:num) (z:num)) /\
          (!(p:form) (w:num).
               (w:num) IN (p1:num->bool) /\
               (!(y:num).
                    (y:num) IN (p1:num->bool) /\
                    (p2:num->num->bool) (w:num) (y:num) /\
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (y:num)
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (p:form)
                        (y:num))
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (w:num)) /\
          (!(Q:bool) (p:form) (w:num).
               (w:num) IN (p1:num->bool) /\
               (!(y:num).
                    (y:num) IN (p1:num->bool) /\
                    (p2:num->num->bool) (w:num) (y:num) /\
                    (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                    ((p1:num->bool),(p2:num->num->bool))
                    (V:(char)list->num->bool)
                    (Box (p:form))
                    (y:num)
                    ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (p:form)
                        (y:num) \/
                        (Q:bool))
               ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                   ((p1:num->bool),(p2:num->num->bool))
                   (V:(char)list->num->bool)
                   (Box (p:form))
                   (w:num) \/
                   (Q:bool)) /\
          (!(w:num) (w':num).
               (p2:num->num->bool) (w:num) (w':num)
               ==> (!(p:form).
                        (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                        ((p1:num->bool),(p2:num->num->bool))
                        (V:(char)list->num->bool)
                        (Box (p:form))
                        (w:num)
                        ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                            ((p1:num->bool),(p2:num->num->bool))
                            (V:(char)list->num->bool)
                            (p:form)
                            (w':num))) /\
          (!(p:form) (w:num).
               (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
               ((p1:num->bool),(p2:num->num->bool))
               (V:(char)list->num->bool)
               (Box (p:form))
               (w:num)
               ==> (!(w':num).
                        (p2:num->num->bool) (w:num) (w':num)
                        ==> (holds:(num->bool)#(num->num->bool)->((char)list->num->bool)->form->num->bool)
                            ((p1:num->bool),(p2:num->num->bool))
                            (V:(char)list->num->bool)
                            (p:form)
                            (w':num))) /\
          (w:num) IN (p1:num->bool) [25]
            by MIZ3_HOL_BRANCHES ["itf"; ""] 1 (ASM_REWRITE_TAC []),6,8,24;
        qed
          by MIZ3_HOL_BRANCHES [""; "itf"; ""] 1 (FIRST_X_ASSUM MATCH_MP_TAC),3,6,8,25;
      qed by MIZ3_HOL_BRANCHES [""; "itf"] 1 (REPEAT STRIP_TAC),3,6,7;
    qed by MIZ3_HOL_BRANCHES [""] 1 (INTRO_TAC "itf"),3,5;
    (ITF:(num->bool)#(num->num->bool)->bool) |= (p:form) [26]
      by MIZ3_HOL_BRANCHES [""] 1 (REWRITE_TAC [valid; FORALL_PAIR_THM; holds_in]),3,4;
  qed
    by MIZ3_HOL_BRANCHES [""] 1 (exec_tactic "let COMPLETENESS_THEOREM_NUM =\n  REWRITE_RULE [num_INFINITE]\n    (INST_TYPE [((parse_type \"num\"), (parse_type \"A\"))]\n       COMPLETENESS_THEOREM_GEN) in\nMATCH_MP_TAC COMPLETENESS_THEOREM_NUM"),3,26;
qed by MIZ3_HOL_BRANCHES [] 1 (REWRITE_TAC [IMP_IMP]),2;
|miz});;

(* ------------------------------------------------------------------------- *)
(* The work horse of the tactic.                                             *)
(* ------------------------------------------------------------------------- *)

module Rule_gl = struct

  (* Some additional theorem-tactics. *)

  let DISCARD_TAC : thm_tactic =
    let truth_tm = concl TRUTH in
    fun th ->
      let tm = concl th in
      if tm = truth_tm then ALL_TAC else
      fun (asl,w as g) ->
        if exists (fun a -> aconv tm (concl(snd a))) asl then ALL_TAC g
        else failwith "DISCARD_TAC: not already present"

  let NEG_RIGHT_TAC (k:thm_tactic) : tactic =
    let pth = MESON []
      `((~P \/ Q) <=> (P ==> Q)) /\
       (~P <=> (P ==> F))` in
    GEN_REWRITE_TAC I [pth] THEN DISCH_THEN k

  let NEG_CONTR_TAC : thm_tactic =
    let pth = MESON [] `~P ==> P ==> Q` in
    fun th -> MATCH_MP_TAC (MATCH_MP pth th) THEN
              FIRST_X_ASSUM MATCH_ACCEPT_TAC

  let NEG_LEFT_TAC : thm_tactic =
    let pth = MESON [] `~P ==> (P \/ Q) ==> Q` in
    MATCH_MP_TAC o MATCH_MP pth

  (* Non-recursive building block tactics. *)

  let GEN_BOX_RIGHT_TAC (kacc:thm_tactic) (kholds:thm_tactic): tactic =
    let ptac =
      CONJ_TAC THENL
      [FIRST_ASSUM MATCH_ACCEPT_TAC;
       GEN_TAC THEN
       DISCH_THEN (CONJUNCTS_THEN2 ASSUME_TAC
                                   (CONJUNCTS_THEN2 kacc kholds))] in
    let ttac th = (MATCH_MP_TAC th THEN ptac) in
    USE_THEN "boxr1" ttac ORELSE USE_THEN "boxr2" ttac

  let HOLDS_NNFC_UNFOLD_CONV : conv =
    GEN_REWRITE_CONV TOP_DEPTH_CONV
      [HOLDS_NNFC_UNFOLD; OR_CLAUSES; AND_CLAUSES] THENC
    NNFC_CONV

  let STRIP_HOLDS_TCL:thm_tactical =
    let strip_tcl:thm_tactical = FIRST_TCL [CONJUNCTS_THEN; DISJ_CASES_THEN] in
    let rule = CONV_RULE HOLDS_NNFC_UNFOLD_CONV in
    fun ttac -> REPEAT_TCL strip_tcl ttac o rule

  let ASSUME_HOLDS_LITERAL_TAC:thm_tactic =
    let rewr_tac th =
      let pth = MESON[]
        `(T \/ p <=> T) /\ (p \/ T <=> T) /\
         (F \/ p <=> p) /\ (p \/ F <=> p)` in
        GEN_REWRITE_TAC DEPTH_CONV [th; pth] in
    let lbl_tac th = rewr_tac th THEN
                     CONTR_TAC th ORELSE
                     DISCARD_TAC th ORELSE
                     LABEL_TAC "holds" th in
    fun th ->
      rewr_tac th THEN
      FIRST (mapfilter (fun ttac -> ttac th)
                      [NEG_CONTR_TAC; NEG_LEFT_TAC; lbl_tac])

  (* Non-recursive building box theorem-tacticals. *)

  let STEP_BOXL1_TCL : thm_tactical = fun k acc ->
    USE_THEN "boxl1" (fun boxl1 ->
      try let f = MATCH_MP (MATCH_MP boxl1 acc) in
          ASSUM_LIST (MAP_EVERY (STRIP_HOLDS_TCL k) o mapfilter f)
      with Failure _ -> ALL_TAC)

  let STEP_BOXL2_TCL : thm_tactical = fun k hth ->
    USE_THEN "boxl2" (fun boxl2 ->
      try let f = MATCH_MP (MATCH_MP boxl2 hth) in
          ASSUM_LIST (MAP_EVERY (STRIP_HOLDS_TCL k) o mapfilter f)
      with Failure _ -> ALL_TAC)

  let ACC_TCL:thm_tactical = fun k acc ->
    USE_THEN "trans" (fun trans ->
      let f = MATCH_MP (MATCH_MP trans acc) in
      ASSUM_LIST (MAP_EVERY k o mapfilter f))

  (* Recursive theorem-tacticals. *)

  let rec HOLDS_TAC:thm_tactic = fun th ->
    ASSUME_HOLDS_LITERAL_TAC th THEN
    TRY (STEP_BOXL2_TCL HOLDS_TAC th)

  let rec SATURATE_ACC_TCL:thm_tactical = fun ttac th ->
    LABEL_TAC "acc" th THEN
    STEP_BOXL1_TCL ttac th THEN
    ACC_TCL (SATURATE_ACC_TCL ttac) th

  let SATURATE_ACC_TAC:thm_tactic = fun th g ->
    (STEP_BOXL1_TCL HOLDS_TAC th THEN
    SATURATE_ACC_TCL HOLDS_TAC th)
    g

  let BOX_RIGHT_TAC = GEN_BOX_RIGHT_TAC SATURATE_ACC_TAC HOLDS_TAC

  (* Sort atoms in disjunctions. *)

  let dest_holds = function
      Comb(Comb(Comb(Comb(Const("holds",_),_),_),tm),_) -> tm
    | _ -> failwith "dest_holds"

  (* let is_holds = can dest_holds *)

  let dest_box = function
      Comb(Const("Box",_),tm) -> tm
    | _ -> failwith "dest_box"

  let is_box = can dest_box

  let rank tm =
    try 0,dest_holds(dest_neg tm) with Failure _ ->
    try let x = dest_holds tm in
        try 1,dest_box x with Failure _ -> 2,x
    with Failure _ -> 3,tm (* This case should never occur in practice. *)

  (* Must be a total order, otherwise we may have loops in the main tactic. *)
  let lt tm1 tm2 =
    let c1 = compare tm1 tm2 in
    if c1 = 0 then false else
    let r1,x1 = rank tm1
    and r2,x2 = rank tm2 in
    if r1 <> r2 then r1 < r2 else
    let c2 = compare x1 x2 in
    if c2 = 0 then c1 > 0 else
    if free_in x1 x2 then true else
    if free_in x2 x1 then false else
    c2 > 0

  let SORT_BOX_CONV : conv =
    let f = list_mk_disj o uniq o mergesort lt o striplist dest_disj in
    fun tm -> DISJ_ACI_RULE (mk_eq(tm,f tm))

  let SORT_BOX_TAC : tactic = CONV_TAC SORT_BOX_CONV

  (* Main tactic. *)

  let GL_RIGHT_TAC : tactic =
    CONV_TAC (HOLDS_NNFC_UNFOLD_CONV) THEN
    PURE_ASM_REWRITE_TAC[AND_CLAUSES; OR_CLAUSES; NOT_CLAUSES] THEN
    CONV_TAC CNF_CONV THEN
    REPEAT CONJ_TAC THEN
    TRY (NEG_RIGHT_TAC HOLDS_TAC)

  let GL_STEP_TAC : tactic =
    (FIRST o map CHANGED_TAC)
      [GL_RIGHT_TAC;
       SORT_BOX_TAC THEN BOX_RIGHT_TAC]

  let INNER_GL_TAC : tactic = REPEAT GL_STEP_TAC

end;;

(* ------------------------------------------------------------------------- *)
(* Generate a countermodel.                                                  *)
(* ------------------------------------------------------------------------- *)

let the_gl_countermodel : term ref = ref `F`;;

let GL_BUILD_COUNTERMODEL : tactic =
  let drop_labels =
    ["trans"; "boxr1"; "boxr2"; "boxl1"; "boxl2"] in
  let drop_assumption s = mem s drop_labels in
  let filter_asl =
    mapfilter (fun s,t -> if drop_assumption s then fail() else concl t ) in
  fun asl,w ->
    let l = filter_asl asl in
    the_gl_countermodel :=
      end_itlist (curry mk_conj) (l @ map mk_neg (striplist dest_disj w));
    failwith
      "Contermodel stored in reference the_gl_countermodel.";;

(* ------------------------------------------------------------------------- *)
(* Top-level invocation.                                                     *)
(* ------------------------------------------------------------------------- *)

let GL_TAC : tactic =
  REPEAT GEN_TAC THEN REPEAT (CONV_TAC let_CONV) THEN REPEAT GEN_TAC THEN
  REWRITE_TAC[diam_DEF; dotbox_DEF] THEN MATCH_MP_TAC COMPLETENESS_NUM THEN
  REPEAT GEN_TAC THEN INTRO_TAC "trans boxr1 boxr2 boxl1 boxl2 w" THEN
  REPEAT GEN_TAC THEN Rule_gl.INNER_GL_TAC THEN GL_BUILD_COUNTERMODEL;;

let GL_RULE (tm:term) : thm =
  prove(tm,GL_TAC);;

(* ------------------------------------------------------------------------- *)
(* Some arithmetical principles investigated via provability in GL           *)
(*                                                                           *)
(* Modal formulas can be realised as sentences (i.e. closed formulas) of     *)
(* Peano Arithmetic (PA). The Box is thus interpreted as the predicate of    *)
(* formal provability in PA, Bew(x).                                         *)
(*                                                                           *)
(* Under this interpretation, we will read modal formulas as follows:        *)
(* - Box p = p is provable in PA;                                            *)
(* - Not (Box (Not p)) = p is consistent with PA                             *)
(* - Not (Box p) = p is unprovable in PA                                     *)
(* - Box (Not p) = p is refutable in PA                                      *)
(* - (Box p) || (Box (Not p)) = p is decidable in PA                         *)
(* - Not (Box p) && Not (Box (Not p)) = p is undecidable in PA               *)
(* - Box (p <-> q) = p and q are equivalent over PA                          *)
(* - Box (False) = PA is inconsistent                                        *)
(* - Not (Box False) = Diam True = PA is consistent                          *)
(* ------------------------------------------------------------------------- *)

(*---------------------------------------------------------------------------*)
(* Formalised Second Incompleteness Theorem:                                 *)
(* In PA, the following is provable: If PA is consistent, it cannot prove    *)
(* its own consistency                                                       *)
(*---------------------------------------------------------------------------*)

let GL_second_incompleteness_theorem = (Miz3_inline.theorem "@binding:GL/decid.ml:304:4:GL_second_incompleteness_theorem:0" {miz|(|-- :form->bool) (Not Box (False:form) --> Not Box Diam (True:form)) [1] by ACCEPT_TAC (time GL_RULE (parse_term "|-- (Not (Box False) --> Not (Box (Diam True)))"));
|miz});;

(*---------------------------------------------------------------------------*)
(* PA ignores unprovability statements                                       *)
(*---------------------------------------------------------------------------*)

let GL_PA_ignorance = (Miz3_inline.theorem "@binding:GL/decid.ml:311:4:GL_PA_ignorance:0" {miz|!(p:form). (|-- :form->bool) (Box (False:form) <-> Box Diam (p:form)) [1] by ACCEPT_TAC (time GL_RULE (parse_term "!p. |-- ((Box False) <-> Box (Diam p))"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* If PA does not prove its inconsistency, then its consistency is           *)
(*   undecidable.                                                            *)
(* ------------------------------------------------------------------------- *)

let GL_PA_undecidability_of_consistency = (Miz3_inline.theorem "@binding:GL/decid.ml:319:4:GL_PA_undecidability_of_consistency:0" {miz|(|-- :form->bool)
(Not Box Box (False:form) -->
 Not Box Not Box (False:form) && Not Box Not Not Box (False:form)) [1] by ACCEPT_TAC (time GL_RULE
  (parse_term
     "|-- ( Not (Box (Box False))\n         --> Not (Box (Not (Box False))) &&\n             Not (Box (Not (Not (Box False)))) )"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* If a sentence is equivalent to its own unprovability, and if PA does not  *)
(* prove its inconsistency, then that sentence is undecidable.               *)
(* ------------------------------------------------------------------------- *)

let GL_undecidability_of_Godels_formula = (Miz3_inline.theorem "@binding:GL/decid.ml:329:4:GL_undecidability_of_Godels_formula:0" {miz|!(p:form).
    (|-- :form->bool)
    (Box ((p:form) <-> Not Box (p:form)) && Not Box Box (False:form) -->
     Not Box (p:form) && Not Box Not (p:form)) [1] by ACCEPT_TAC (time GL_RULE
  (parse_term
     "!p. |-- ( Box (p <-> Not (Box p)) && Not (Box (Box False))\n             --> Not (Box p) && Not (Box (Not p)) )"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* If a reflection principle implies the second iterated consistency         *)
(*   assertion, then the converse implication holds too.                     *)
(* ------------------------------------------------------------------------- *)

let GL_reflection_and_iterated_consistency = (Miz3_inline.theorem "@binding:GL/decid.ml:338:4:GL_reflection_and_iterated_consistency:0" {miz|!(p:form).
    (|-- :form->bool)
    (Box ((Box (p:form) --> (p:form)) --> Diam Diam (True:form)) -->
     Diam Diam (True:form) -->
     Box (p:form) -->
     (p:form)) [1] by ACCEPT_TAC (time GL_RULE
  (parse_term
     "!p. |-- ( Box ((Box p --> p) --> Diam (Diam True))\n             --> (Diam (Diam True) --> (Box p --> p)) )"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* A Godel sentence is equiconsistent with a consistency statement           *)
(* ------------------------------------------------------------------------- *)

let GL_Godel_sentence_equiconsistent_consistency = (Miz3_inline.theorem "@binding:GL/decid.ml:346:4:GL_Godel_sentence_equiconsistent_consistency:0" {miz|!(p:form).
    (|-- :form->bool)
    (Box ((p:form) <-> Not Box (p:form)) <->
     Box ((p:form) <-> Not Box (False:form))) [1] by ACCEPT_TAC (time GL_RULE
  (parse_term
     "!p. |-- ( Box (p <-> Not (Box p)) <-> Box (p <-> Not (Box False)) )"));
|miz});;

(* ------------------------------------------------------------------------- *)
(* For any arithmetical senteces p q, p is equivalent to unprovability       *)
(* of q --> p iff p is equivalent to consistency of q                        *)
(* ------------------------------------------------------------------------- *)

let GL_arithmetical_fixpoint = (Miz3_inline.theorem "@binding:GL/decid.ml:354:4:GL_arithmetical_fixpoint:0" {miz|!(p:form) (q:form).
    (|-- :form->bool)
    (Dotbox ((p:form) <-> Not Box ((q:form) --> (p:form))) <->
     Dotbox ((p:form) <-> Diam (q:form))) [1] by ACCEPT_TAC (time GL_RULE
  (parse_term
     "!p q. |-- ( Dotbox (p <-> Not (Box (q --> p))) <->\n               Dotbox (p <-> Diam q) )"));
|miz});;
