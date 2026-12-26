module Control.Category.Free.Symmetric

import Control.Category
import Control.Relation
import Control.Relation.Closure
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Permutation

%default total

public export
data FreeSymmetricSeg : (sig : Hom (List obj)) -> Hom (List obj) where
  Map : {xs,ys,ys' : _} -> sig ys ys' ->
        FreeSymmetricSeg sig (xs ++ ys) (xs ++ ys')
  Permute : {xs : _} -> (p : Permutation (List.length xs)) ->
            FreeSymmetricSeg sig xs (permuteList xs p)

||| The free (strict) symmetric monoidal category on the *signature*
||| `sig`, an indexed datatype of abstract morphisms.
|||
||| This can be thought of as a monoidal category of string diagrams
||| themselves, equipped with their natural category operations. The
||| signature is then a set of "primitive" morphisms that the diagrams
||| may contain.
public export
FreeSymmetric : (sig : Hom (List obj)) -> Hom (List obj)
FreeSymmetric = TransClosure . FreeSymmetricSeg


public export
Category (FreeSymmetric sig) where
  (Permute p :: fs) . [Permute {xs} p'] =
    replace {p = FreeSymmetricSeg _ _} (permuteListComp _ _ _) (Permute _) :: fs
  fs . (g :: gs) = g :: fs . gs
  fs . [] = fs
  id = reflexive


public export
braidAction : (m, n : Nat) -> Permutation (m + n)
braidAction Z _ = identity
braidAction (S m) n = (rewrite plusCommutative m n in weakenN m last) :: braidAction m n

export
braidActionList : (xs, ys : List a) -> permuteList (xs ++ ys)
                                        (rewrite lengthConcat xs ys in
                                          braidAction (length xs) (length ys)) = ys ++ xs
braidActionList xs ys = believe_me $ Refl {x = ys ++ xs}

||| The left whiskering operation on string diagrams.
public export
whiskerl : {ys,zs : _} -> FreeSymmetric sig xs ys -> FreeSymmetric sig (zs ++ xs) (zs ++ ys)
whiskerl [] = []
whiskerl {ys=b,zs=c} (Map {xs,ys,ys'} m :: fs) =
  (rewrite appendAssociative c xs ys in
   replace {p = FreeSymmetricSeg _ _} (sym $ appendAssociative c xs ys') (Map m)) :: whiskerl fs
whiskerl {ys,zs} (Permute {xs} p :: fs) =
  (replace {p = FreeSymmetricSeg _ _}
    (trans (sym $ permuteListHoriz zs identity xs p)
      (cong (++ permuteList xs p) (permuteListId zs))) $ Permute _) :: whiskerl fs

||| The right whiskering operation on string diagrams.
public export
whiskerr : {ys,zs : _} -> FreeSymmetric sig xs ys -> FreeSymmetric sig (xs ++ zs) (ys ++ zs)
whiskerr [] = []
whiskerr {ys=b,zs=c} (Map {xs,ys,ys'} m :: fs) = rewrite sym $ appendAssociative xs ys c in
   (replace {p = FreeSymmetricSeg _ _}
    (trans (sym $ permuteListHoriz xs identity (ys ++ c) (rewrite lengthConcat ys c in braidAction (length ys) (length c))) $
      cong2 (++) (permuteListId xs) (braidActionList ys c)) $ Permute _) ::
   (rewrite appendAssociative xs c ys in
     replace {p = FreeSymmetricSeg _ _} (sym $ appendAssociative xs c ys') $ Map m) ::
   ([replace {p = FreeSymmetricSeg _ _}
    (trans (sym $ permuteListHoriz xs identity (c ++ ys') (rewrite lengthConcat c ys' in braidAction (length c) (length ys'))) $
      cong2 (++) (permuteListId xs) (braidActionList c ys')) $ Permute _] >>>
   rewrite appendAssociative xs ys' c in whiskerr fs)
whiskerr {ys,zs} (Permute {xs} p :: fs) =
  (replace {p = FreeSymmetricSeg _ _}
    (trans (sym $ permuteListHoriz xs p zs identity)
      (cong (permuteList xs p ++) (permuteListId zs))) $ Permute _) :: whiskerr fs


public export
CatBifunctor (FreeSymmetric sig) (FreeSymmetric sig) (FreeSymmetric sig) (++) where
  bimap fs gs = whiskerr fs >>> whiskerl gs

public export
Monoidal (FreeSymmetric sig) (++) [] where
  assoc = rewrite appendAssociative a b c in id
  assoc' = rewrite appendAssociative a b c in id
  unitl = id
  unitl' = id
  unitr = rewrite appendNilRightNeutral a in id
  unitr' = rewrite appendNilRightNeutral a in id

public export
Braided (FreeSymmetric sig) (++) [] where
  braid {a,b} = [replace {p = FreeSymmetricSeg _ _} (braidActionList a b) $ Permute _]

public export
MonSymmetric (FreeSymmetric sig) (++) [] where


||| Lift a function on signatures to a function on their free
||| symmetric monoidal categories.
|||
||| This is the action of the free functor on morphisms. It can be
||| used to apply an operation to the primitive morphisms of a
||| string diagram.
public export
mapFree : {s : obj -> obj'} -> ({xs,ys : _} -> sig xs ys -> sig' (map s xs) (map s ys)) ->
          {xs,ys : _} -> FreeSymmetric sig xs ys -> FreeSymmetric sig' (map s xs) (map s ys)
mapFree tr [] = []
mapFree tr (Map {xs,ys,ys'} m :: fs) =
  (rewrite mapAppend s xs ys in
   replace {p = FreeSymmetricSeg sig' _}
     (sym $ mapAppend s xs ys') $ Map (tr m))
    :: mapFree tr fs
mapFree tr (Permute p :: fs) =
  replace {p = FreeSymmetricSeg _ _} (permuteListMap xs p) (Permute _)
    :: mapFree tr fs

||| Lift a function on signatures to a function on their free
||| symmetric monoidal categories.
|||
||| This is a specialized version of `mapFree` where `s = id` (the
||| objects of the input and output signature are the same).
public export
mapFree' : ({xs,ys : _} -> sig xs ys -> sig' xs ys) ->
            {xs,ys : _} -> FreeSymmetric sig xs ys -> FreeSymmetric sig' xs ys
mapFree' tr [] = []
mapFree' tr (Map m :: fs) = Map (tr m) :: mapFree' tr fs
mapFree' tr (Permute p :: fs) = Permute p :: mapFree' tr fs

||| Embed an element of the signature into the free symmetric monoidal
||| category.
|||
||| This is the unit of the free/forgetful adjunction.
public export
pure : {xs,ys : _} -> sig xs ys -> FreeSymmetric sig xs ys
pure m = [Map {xs=[]} m]

||| Collapse a string diagram whose signature is in a symmetric
||| monoidal category into a single morphism in that category.
|||
||| This is the counit of the free/forgetful adjunction.
public export
collapse : {ten,i,xs,ys : _} -> MonSymmetric cat ten i =>
           FreeSymmetric (cat `on` TenSeq ten i) xs ys -> cat (TenSeq ten i xs) (TenSeq ten i ys)
collapse [] = id
collapse (Map m :: fs) = collapse fs <<< mergeAssoc <<< mapr' m <<< splitAssoc
collapse (Permute p :: fs) = collapse fs <<< permute p

||| Given a function interpreting a signature as morphisms inside a
||| symmetric monoidal category, return the interpretation of a string
||| diagram in that category.
public export
interp : {s : obj -> obj'} -> {ten,i : _} -> MonSymmetric cat ten i =>
         ({xs,ys : _} -> sig xs ys -> cat (TenSeq ten i $ map s xs) (TenSeq ten i $ map s ys)) ->
         {xs,ys : _} -> FreeSymmetric sig xs ys -> cat (TenSeq ten i $ map s xs) (TenSeq ten i $ map s ys)
interp tr fs = collapse (mapFree tr fs)

||| Given a function interpreting a signature as morphisms inside a
||| symmetric monoidal category, return the interpretation of a string
||| diagram in that category.
|||
||| This is a specialized version of `interp` where `s = id` (the
||| objects of the signature and category are the same).
public export
interp' : {ten,i : _} -> MonSymmetric cat ten i =>
          ({xs,ys : _} -> sig xs ys -> cat (TenSeq ten i xs) (TenSeq ten i ys)) ->
          {xs,ys : _} -> FreeSymmetric sig xs ys -> cat (TenSeq ten i xs) (TenSeq ten i ys)
interp' tr fs = collapse (mapFree' tr fs)
