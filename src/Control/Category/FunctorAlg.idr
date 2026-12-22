module Control.Category.FunctorAlg

import Control.Category.Core
import Control.Category.Functor

%default total


||| An `f`-algebra in the category `cat` over the object `a`.
public export %inline
FunctorAlg : (cat : Hom obj) -> (f : obj -> obj) -> obj -> Type
FunctorAlg cat f a = cat (f a) a

||| An `f`-coalgebra in the category `cat` over the object `a`.
public export %inline
FunctorCoalg : (cat : Hom obj) -> (f : obj -> obj) -> obj -> Type
FunctorCoalg cat f a = cat a (f a)


||| A witness that `init` is the initial `f`-algebra in the category
||| `cat`. The unique morphism from `init` to any other `f`-algebra is
||| called the *catamorphism*.
|||
||| The object `init` can be thought of as the least fixed-point of
||| the functor `f`, or alternatively as an inductive object derived
||| from `f`. The catamorphism then functions as a categorical model of
||| structural recursion ("folding") for `init`.
public export
interface Catamorphism (0 cat : Hom obj) (0 f : obj -> obj) (0 init : obj) | cat,f where
  constructor MkCatamorphism

  ||| The `f`-algebra morphism of `init`.
  initAlg : FunctorAlg cat f init

  ||| Given an `f`-algebra, return the unique morphism from `init`.
  |||
  ||| This is a wide generalization of `foldr` for arbitrary categories.
  cata : {a : _} -> FunctorAlg cat f a -> cat init a

||| The induced `f`-coalgebra of `init`, the initial `f`-algebra.
||| This is the inverse of `initAlg`.
public export
initCoalg : {f,init : _} -> Catamorphism cat f init => CatEndofunctor cat f => FunctorCoalg cat f init
initCoalg = cata (map' initAlg)


||| A witness that `term` is the terminal `f`-coalgebra in the category
||| `cat`. The unique morphism to `term` to any other `f`-coalgebra is
||| called the *anamorphism*.
|||
||| The object `term` can be thought of as the greatest fixed-point of
||| the functor `f`, or alternatively as a coinductive object derived
||| from `f`. The anamorphism then functions as a categorical model of
||| structural corecursion ("unfolding") for `term`.
public export
interface Anamorphism (0 cat : Hom obj) (0 f : obj -> obj) (0 term : obj) | cat,f where
  constructor MkAnamorphism

  ||| The `f`-coalgebra morphism of `term`.
  termCoalg : FunctorCoalg cat f term

  ||| Given an `f`-algebra, return the unique morphism from `init`.
  |||
  ||| This is a wide generalization of `unfoldr` for arbitrary categories.
  ana : {a : _} -> FunctorCoalg cat f a -> cat a term

||| The induced `f`-algebra of `term`, the terminal `f`-coalgebra.
||| This is the inverse of `termCoalg`.
public export
termAlg : {f,term : _} -> Anamorphism cat f term => CatEndofunctor cat f => FunctorAlg cat f term
termAlg = ana (map' termCoalg)
