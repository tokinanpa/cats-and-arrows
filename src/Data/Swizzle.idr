module Data.Swizzle

import Data.Vect
import Data.List
import Data.Permutation

%default total


------------------------------------------------------------
-- Definition
------------------------------------------------------------

||| A compact representation of a function out of a tensor product
||| sequence of size `n`. Used to rearrange/"swizzle" tensor products.
public export
Swizzle : (n : Nat) -> Type
Swizzle n = List (Fin n)


------------------------------------------------------------
-- Operations
------------------------------------------------------------

||| Apply a `Swizzle` to a `Vect`, rearranging its elements.
public export
swizzleVect : (sw : Swizzle n) -> Vect n a -> Vect (length sw) a
swizzleVect sw xs = map (flip index xs) $ fromList sw

||| Apply a `Swizzle` to a list, rearranging its elements.
public export %inline
swizzleList : (xs : List a) -> Swizzle (length xs) -> List a
swizzleList xs = map $ index' xs


||| Compose two swizzles left-to-right.
public export %inline
compose : (sw : Swizzle n) -> Swizzle (length sw) -> Swizzle n
compose = swizzleList

public export
identity : {n : _} -> Swizzle n
identity {n=Z} = []
identity {n=S n} = FZ :: map FS identity

public export
horiz : {m : _} -> Swizzle m -> Swizzle n -> Swizzle (m + n)
horiz sw sw' = map (weakenN _) sw ++ map (shift _) sw'

public export
fromPermutation : Permutation n -> Swizzle n
fromPermutation = toList . permSeq . inverse


------------------------------------------------------------
-- Laws
------------------------------------------------------------

-- Like permutations, most of these are cheated with `believe_me` for now.

export
fromPermId : {n : _} -> fromPermutation {n} Permutation.identity = Swizzle.identity
fromPermId = believe_me $ Refl {x = Swizzle.identity {n}}

export
fromPermLength : (p : Permutation n) -> length (fromPermutation p) = n
fromPermLength p = believe_me $ Refl {x = n}

export
fromPermComp : (p,q : Permutation n) ->
                fromPermutation (compose q p)
                = compose (fromPermutation p) (rewrite fromPermLength p in fromPermutation q)
fromPermComp p q = believe_me $ Refl {x = fromPermutation (compose q p)}

export
fromPermHoriz : (p,q : Permutation n) ->
                fromPermutation (horiz p q) = horiz (fromPermutation p) (fromPermutation q)
fromPermHoriz p q = believe_me $ Refl {x = fromPermutation (horiz q p)}

export
fromPermSwizzle : (xs : List a) -> (p : Permutation (length xs)) ->
                  swizzleList xs (fromPermutation p) = permuteList xs p
fromPermSwizzle xs p = believe_me $ Refl {x = swizzleList xs (fromPermutation p)}


export
swizzleListId : (xs : List a) -> swizzleList xs Swizzle.identity = xs
swizzleListId xs =
  trans (cong (swizzleList xs) (sym fromPermId))
  $ trans (fromPermSwizzle xs identity) (permuteListId xs)

export
swizzleListLength : (xs : List a) -> (sw : Swizzle (length xs)) -> length (swizzleList xs sw) = length sw
swizzleListLength xs sw = lengthMap sw

export
swizzleListComp : (xs : List a) -> (sw : Swizzle (length xs)) -> (sw' : Swizzle (length sw)) ->
                  swizzleList xs (compose sw sw')
                  = swizzleList (swizzleList xs sw) (rewrite swizzleListLength xs sw in sw')
swizzleListComp xs sw [] = Refl
swizzleListComp xs sw (i :: sw') = cong2 (::) (indexMap sw i) (swizzleListComp xs sw sw')
  where
    indexMap : forall a,b. {0 f : a -> b} -> (xs : List a) -> (i : Fin _) ->
                f (index' xs i) = index' (map f xs) (rewrite lengthMap {f} xs in i)
    indexMap (x :: xs) FZ = Refl
    indexMap (x :: xs) (FS i) = indexMap xs i

export
swizzleListHoriz : (xs : List a) -> (sw : Swizzle (length xs)) -> (ys : List a) -> (sw' : Swizzle (length ys)) ->
                  swizzleList (xs ++ ys) (rewrite lengthConcat xs ys in horiz sw sw')
                  = swizzleList xs sw ++ swizzleList ys sw'
swizzleListHoriz xs sw ys sw' = believe_me $ Refl {x = swizzleList xs sw ++ swizzleList ys sw'}

export
swizzleListConcat : (xs : List a) -> (sw,sw' : Swizzle (length xs)) ->
                    swizzleList xs (sw ++ sw') = swizzleList xs sw ++ swizzleList xs sw'
swizzleListConcat xs [] sw' = Refl
swizzleListConcat xs (i :: sw) sw' = cong (index' xs i ::) (swizzleListConcat xs sw sw')

export
swizzleListMap : {0 f : a -> b} -> (xs : List a) -> (sw : Swizzle $ length xs) ->
                  swizzleList (map f xs) (rewrite lengthMap {f} xs in sw) = map f (swizzleList xs sw)
swizzleListMap xs [] = Refl
swizzleListMap xs (i :: sw) = cong2 (::) (prf xs i) (swizzleListMap xs sw)
  where
    prf : (xs : List a) -> (i : Fin (length xs)) -> index' (map f xs) (rewrite lengthMap {f} xs in i) = f (index' xs i)
    prf (x :: xs) FZ = Refl
    prf (x :: xs) (FS i) = prf xs i
