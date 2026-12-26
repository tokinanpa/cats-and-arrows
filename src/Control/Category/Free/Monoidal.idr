module Control.Category.Free.Monoidal

import Control.Category
import Control.Relation
import Control.Relation.Closure
import Data.Fin
import Data.List
import Data.List.Quantifiers

%default total

public export
data FreeMonoidalSeg : (sig : Hom (List obj)) -> Hom (List obj) where
  Map : {xs,ys,ys',zs : _} -> sig ys ys' ->
        FreeMonoidalSeg sig (xs ++ ys ++ zs) (xs ++ ys' ++ zs)

||| The free (strict) monoidal category on the *signature* `sig`, an
||| indexed datatype of abstract morphisms.
|||
||| This can be thought of as a monoidal category of string diagrams
||| themselves, equipped with their natural category operations. The
||| signature is then a set of "primitive" morphisms that the diagrams
||| may contain.
public export
FreeMonoidal : (sig : Hom (List obj)) -> Hom (List obj)
FreeMonoidal = TransClosure . FreeMonoidalSeg


public export
Category (FreeMonoidal sig) where
  (.) = flip transitive
  id = reflexive

||| The left whiskering operation on string diagrams.
public export
whiskerl : {ys,zs : _} -> FreeMonoidal sig xs ys -> FreeMonoidal sig (zs ++ xs) (zs ++ ys)
whiskerl [] = []
whiskerl {ys=b,zs=c} (Map {xs,ys,ys',zs} m :: fs) =
  rewrite appendAssociative c xs (ys ++ zs)
  in Map m ::
      replace {p = flip (FreeMonoidal sig) (c ++ b)}
        (appendAssociative c xs (ys' ++ zs))
        (whiskerl fs)

||| The right whiskering operation on string diagrams.
public export
whiskerr : {ys,zs : _} -> FreeMonoidal sig xs ys -> FreeMonoidal sig (xs ++ zs) (ys ++ zs)
whiskerr [] = []
whiskerr {ys=b,zs=c} (Map {xs,ys,ys',zs} m :: fs) =
  rewrite sym $ appendAssociative xs (ys ++ zs) c
  in rewrite sym $ appendAssociative ys zs c
  in Map m ::
      replace {p = flip (FreeMonoidal sig) (b ++ c)}
      (trans (sym $ appendAssociative xs (ys' ++ zs) c)
             (sym $ cong (xs++) $ appendAssociative ys' zs c))
      (whiskerr fs)

public export
CatBifunctor (FreeMonoidal sig) (FreeMonoidal sig) (FreeMonoidal sig) (++) where
  bimap fs gs = whiskerr fs >>> whiskerl gs

public export
Monoidal (FreeMonoidal sig) (++) [] where
  assoc = rewrite appendAssociative a b c in id
  assoc' = rewrite appendAssociative a b c in id
  unitl = id
  unitl' = id
  unitr = rewrite appendNilRightNeutral a in id
  unitr' = rewrite appendNilRightNeutral a in id


||| Lift a function on signatures to a function on their free
||| monoidal categories.
|||
||| This is the action of the free functor on morphisms. It can be
||| used to apply an operation to the primitive morphisms of a
||| string diagram.
public export
mapFree : {s : obj -> obj'} -> ({xs,ys : _} -> sig xs ys -> sig' (map s xs) (map s ys)) ->
          {xs,ys : _} -> FreeMonoidal sig xs ys -> FreeMonoidal sig' (map s xs) (map s ys)
mapFree tr [] = []
mapFree tr (Map {xs,ys,ys',zs} m :: fs) =
  (rewrite mapAppend s xs (ys ++ zs) in
   rewrite mapAppend s ys zs in
   replace {p = FreeMonoidalSeg sig' _}
     (sym $ trans (mapAppend s xs (ys' ++ zs))
            (cong (map s xs ++) (mapAppend s ys' zs))) $ Map (tr m))
    :: mapFree tr fs

||| Lift a function on signatures to a function on their free
||| monoidal categories.
|||
||| This is a specialized version of `mapFree` where `s = id` (the
||| objects of the input and output signature are the same).
public export
mapFree' : ({xs,ys : _} -> sig xs ys -> sig' xs ys) ->
            {xs,ys : _} -> FreeMonoidal sig xs ys -> FreeMonoidal sig' xs ys
mapFree' tr [] = []
mapFree' tr (Map m :: fs) = Map (tr m) :: mapFree' tr fs

||| Embed an element of the signature into the free monoidal category.
|||
||| This is the unit of the free/forgetful adjunction.
public export
pure : {xs,ys : _} -> sig xs ys -> FreeMonoidal sig xs ys
pure m =
  rewrite sym $ appendNilRightNeutral xs in
  rewrite sym $ appendNilRightNeutral ys in [Map {xs=[],zs=[]} m]

||| Collapse a string diagram whose signature is in a monoidal
||| category into a single morphism in that category.
|||
||| This is the counit of the free/forgetful adjunction.
public export
collapse : {ten,i,xs,ys : _} -> Monoidal cat ten i =>
           FreeMonoidal (cat `on` TenSeq ten i) xs ys -> cat (TenSeq ten i xs) (TenSeq ten i ys)
collapse [] = id
collapse (Map m :: fs) = collapse fs <<< applyAssoc m

||| Given a function interpreting a signature as morphisms inside a
||| monoidal category, return the interpretation of a string diagram
||| in that category.
public export
interp : {s : obj -> obj'} -> {ten,i : _} -> Monoidal cat ten i =>
         ({xs,ys : _} -> sig xs ys -> cat (TenSeq ten i $ map s xs) (TenSeq ten i $ map s ys)) ->
         {xs,ys : _} -> FreeMonoidal sig xs ys -> cat (TenSeq ten i $ map s xs) (TenSeq ten i $ map s ys)
interp tr fs = collapse (mapFree tr fs)

||| Given a function interpreting a signature as morphisms inside a
||| monoidal category, return the interpretation of a string diagram
||| in that category.
|||
||| This is a specialized version of `interp` where `s = id` (the
||| objects of the signature and category are the same).
public export
interp' : {ten,i : _} -> Monoidal cat ten i =>
          ({xs,ys : _} -> sig xs ys -> cat (TenSeq ten i xs) (TenSeq ten i ys)) ->
          {xs,ys : _} -> FreeMonoidal sig xs ys -> cat (TenSeq ten i xs) (TenSeq ten i ys)
interp' tr fs = collapse (mapFree' tr fs)
