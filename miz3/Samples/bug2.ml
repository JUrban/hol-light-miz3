let FOO = (Miz3_inline.native_theorem "@binding:miz3/Samples/bug2.ml:1:4:FOO:0" {miz|
  let P be num->bool;
  assume !x. P x \/ ~P x;
  thus (~ ~ ?x. P x) ==> ?x. P x;
|miz});;
