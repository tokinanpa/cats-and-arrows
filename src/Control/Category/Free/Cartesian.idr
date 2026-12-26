module Control.Category.Free.Cartesian

import Control.Category
import Control.Relation
import Control.Relation.Closure
import Data.Fin
import Data.List
import Data.List.Quantifiers
import Data.Permutation
import Control.Category.Free.Symmetric

%default total

public export
data FreeCartesianSeg : (sig : Hom (List obj)) -> Hom (List obj) where
  Map : {xs,ys,ys' : _} -> sig ys ys' ->
        FreeCartesianSeg sig (xs ++ ys) (xs ++ ys')
  Swizzle : {xs : _} -> (p : Swizzle (List.length xs)) ->
            FreeCartesianSeg sig xs (swizzleList xs p)

||| The free (strict) cartesian monoidal category on the *signature*
||| `sig`, an indexed datatype of abstract morphisms.
|||
||| This can be thought of as a monoidal category of string diagrams
||| themselves, equipped with their natural category operations. The
||| signature is then a set of "primitive" morphisms that the diagrams
||| may contain.
public export
FreeCartesian : (sig : Hom (List obj)) -> Hom (List obj)
FreeCartesian = TransClosure . FreeCartesianSeg


public export
Category (FreeCartesian sig) where
  (Swizzle sw :: fs) . [Swizzle {xs} sw'] =
    replace {p = FreeCartesianSeg _ _} (swizzleListComp _ _ _) (Swizzle _) :: fs
  fs . (g :: gs) = g :: fs . gs
  fs . [] = fs
  id = reflexive


||| The left whiskering operation on string diagrams.
public export
whiskerl : {ys,zs : _} -> FreeCartesian sig xs ys -> FreeCartesian sig (zs ++ xs) (zs ++ ys)
whiskerl [] = []
whiskerl {ys=b,zs=c} (Map {xs,ys,ys'} m :: fs) =
  (rewrite appendAssociative c xs ys in
   replace {p = FreeCartesianSeg _ _} (sym $ appendAssociative c xs ys') (Map m)) :: whiskerl fs
whiskerl {ys,zs} (Swizzle {xs} sw :: fs) =
  (replace {p = FreeCartesianSeg _ _}
    (trans (swizzleListHoriz zs identity xs sw)
      (cong (++ swizzleList xs sw) (swizzleListId zs))) $ Swizzle _) :: whiskerl fs

||| The right whiskering operation on string diagrams.
public export
whiskerr : {ys,zs : _} -> FreeCartesian sig xs ys -> FreeCartesian sig (xs ++ zs) (ys ++ zs)
whiskerr [] = []
whiskerr {ys=b,zs=c} (Map {xs,ys,ys'} m :: fs) = rewrite sym $ appendAssociative xs ys c in
   (replace {p = FreeCartesianSeg _ _}
    (trans (swizzleListHoriz xs identity (ys ++ c) (rewrite lengthConcat ys c in braidAction (length ys) (length c))) $
      cong2 (++) (swizzleListId xs) (braidActionList ys c))
    $ Swizzle _) ::
   (rewrite appendAssociative xs c ys in
     replace {p = FreeCartesianSeg _ _} (sym $ appendAssociative xs c ys') $ Map m) ::
   (replace {p = FreeCartesianSeg _ _}
    (trans (swizzleListHoriz xs identity (c ++ ys') (rewrite lengthConcat c ys' in braidAction (length c) (length ys'))) $ cong2 (++) (swizzleListId xs) (braidActionList c ys'))
    $ Swizzle _) ::
   rewrite appendAssociative xs ys' c in whiskerr fs
  where
    braidAction : (m, n : Nat) -> Swizzle (m + n)
    braidAction m n = map (shift m) (identity {n}) ++ map (weakenN n) (identity {n=m})

    braidActionList : (xs, ys : List a) -> swizzleList (xs ++ ys)
                                            (rewrite lengthConcat xs ys in
                                              braidAction (length xs) (length ys)) = ys ++ xs
    braidActionList xs ys = believe_me $ Refl {x = ys ++ xs}
whiskerr {ys,zs} (Swizzle {xs} sw :: fs) =
  (replace {p = FreeCartesianSeg _ _}
    (trans (swizzleListHoriz xs sw zs identity)
      (cong (swizzleList xs sw ++) (swizzleListId zs))) $ Swizzle _) :: whiskerr fs


public export
CatBifunctor (FreeCartesian sig) (FreeCartesian sig) (FreeCartesian sig) (++) where
  bimap fs gs = whiskerr fs >>> whiskerl gs

public export
Monoidal (FreeCartesian sig) (++) [] where
  assoc = rewrite appendAssociative a b c in id
  assoc' = rewrite appendAssociative a b c in id
  unitl = id
  unitl' = id
  unitr = rewrite appendNilRightNeutral a in id
  unitr' = rewrite appendNilRightNeutral a in id

public export
Cartesian (FreeCartesian sig) (++) [] where
  projl =
    [replace {p = FreeCartesianSeg _ _}
    (trans (swizzleListHoriz a identity b []) $
      trans (appendNilRightNeutral _) (swizzleListId a))
    $ Swizzle _]
  projr =
    [replace {p = FreeCartesianSeg _ _}
    (trans (swizzleListHoriz a [] b identity) (swizzleListId b))
    $ Swizzle _]
  prod f g = split {ten=List.(++)} >>> bimap {f=List.(++)} f g
  split =
    [replace {p = FreeCartesianSeg _ _}
    (trans (swizzleListConcat a identity identity)
      (cong2 (++) (swizzleListId a) (swizzleListId a)))
    $ Swizzle _]
  elim = [Swizzle []]

public export %hint
FreeCartesianBraided : Braided (FreeCartesian sig) (++) []
FreeCartesianBraided = FromCartesian

public export %hint
FreeCartesianSymmetric : MonSymmetric (FreeCartesian sig) (++) []
FreeCartesianSymmetric = FromCartesian


||| Lift a function on signatures to a function on their free
||| cartesian monoidal categories.
|||
||| This is the action of the free functor on morphisms. It can be
||| used to apply an operation to the primitive morphisms of a
||| string diagram.
public export
mapFree : {s : obj -> obj'} -> ({xs,ys : _} -> sig xs ys -> sig' (map s xs) (map s ys)) ->
          {xs,ys : _} -> FreeCartesian sig xs ys -> FreeCartesian sig' (map s xs) (map s ys)
mapFree tr [] = []
mapFree tr (Map {xs,ys,ys'} m :: fs) =
  (rewrite mapAppend s xs ys in
   replace {p = FreeCartesianSeg sig' _}
     (sym $ mapAppend s xs ys') $ Map (tr m))
    :: mapFree tr fs
mapFree tr (Swizzle {xs} sw :: fs) =
  replace {p = FreeCartesianSeg _ _} (swizzleListMap xs sw) (Swizzle _)
    :: mapFree tr fs

||| Lift a function on signatures to a function on their free
||| cartesian monoidal categories.
|||
||| This is a specialized version of `mapFree` where `s = id` (the
||| objects of the input and output signature are the same).
public export
mapFree' : ({xs,ys : _} -> sig xs ys -> sig' xs ys) ->
            {xs,ys : _} -> FreeCartesian sig xs ys -> FreeCartesian sig' xs ys
mapFree' tr [] = []
mapFree' tr (Map m :: fs) = Map (tr m) :: mapFree' tr fs
mapFree' tr (Swizzle sw :: fs) = Swizzle sw :: mapFree' tr fs

||| Embed an element of the signature into the free cartesian monoidal
||| category.
|||
||| This is the unit of the free/forgetful adjunction.
public export
pure : {xs,ys : _} -> sig xs ys -> FreeCartesian sig xs ys
pure m = [Map {xs=[]} m]

||| Collapse a string diagram whose signature is in a cartesian
||| monoidal category into a single morphism in that category.
|||
||| This is the counit of the free/forgetful adjunction.
public export
collapse : {ten,i,xs,ys : _} -> Cartesian cat ten i =>
           FreeCartesian (cat `on` TenSeq ten i) xs ys -> cat (TenSeq ten i xs) (TenSeq ten i ys)
collapse [] = id
collapse (Map m :: fs) = collapse fs <<< mergeAssoc <<< mapr' m <<< splitAssoc
collapse (Swizzle sw :: fs) = collapse fs <<< swizzle sw

||| Given a function interpreting a signature as morphisms inside a
||| cartesian monoidal category, return the interpretation of a string
||| diagram in that category.
public export
interp : {s : obj -> obj'} -> {ten,i : _} -> Cartesian cat ten i =>
         ({xs,ys : _} -> sig xs ys -> cat (TenSeq ten i $ map s xs) (TenSeq ten i $ map s ys)) ->
         {xs,ys : _} -> FreeCartesian sig xs ys -> cat (TenSeq ten i $ map s xs) (TenSeq ten i $ map s ys)
interp tr fs = collapse (mapFree tr fs)

||| Given a function interpreting a signature as morphisms inside a
||| cartesian monoidal category, return the interpretation of a string
||| diagram in that category.
|||
||| This is a specialized version of `interp` where `s = id` (the
||| objects of the signature and category are the same).
public export
interp' : {ten,i : _} -> Cartesian cat ten i =>
          ({xs,ys : _} -> sig xs ys -> cat (TenSeq ten i xs) (TenSeq ten i ys)) ->
          {xs,ys : _} -> FreeCartesian sig xs ys -> cat (TenSeq ten i xs) (TenSeq ten i ys)
interp' tr fs = collapse (mapFree' tr fs)
