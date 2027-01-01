import P043RotationBlockAlgebra
import Mathlib.Algebra.Module.Pi
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace Knot036.SourceBlocks
open KnotHolonomy.P043RotationBlockAlgebra

variable (K : Type*) [Ring K] (A W : Type*) (B Y : Bool → Type*)
  [AddCommGroup A] [Module K A] [AddCommGroup W] [Module K W]
  [∀ k, AddCommGroup (B k)] [∀ k, Module K (B k)]
  [∀ k, AddCommGroup (Y k)] [∀ k, Module K (Y k)]
  (Cf : A →ₗ[K] W) (Cg : (B false × B true) →ₗ[K] W) (Af : W →ₗ[K] A)
  (Gi : A →ₗ[K] Y false) (Go : A →ₗ[K] Y true)
  (Ai : Y false →ₗ[K] A) (Ao : Y true →ₗ[K] A)
  (Fi : B false →ₗ[K] Y false) (Fo : B true →ₗ[K] Y true)
  (Pi : Y false →ₗ[K] B false) (Po : Y true →ₗ[K] B true)
  (Bc : W →ₗ[K] B false) (Oc : W →ₗ[K] B true)

variable
  (MapF : (A × ((b : Bool) → B b)) →ₗ[K] (W × ((b : Bool) → Y b))) (MapB : (W × ((b : Bool) → Y b)) →ₗ[K] (A × ((b : Bool) → B b)))
  (ReadFCompact : ∀ s, (MapF s).1 = Cf s.1 + Cg (s.2 false, s.2 true))
  (ReadFIncoming : ∀ s, (MapF s).2 false = -(Gi s.1) + Fi (s.2 false))
  (ReadFOutgoing : ∀ s, (MapF s).2 true = -(Go s.1) + Fo (s.2 true))
  (ReadBOriginal : ∀ s, (MapB s).1 = Af s.1 - Ai (s.2 false) - Ao (s.2 true))
  (ReadBIncoming : ∀ s, (MapB s).2 false = Bc s.1 + Pi (s.2 false))
  (ReadBOutgoing : ∀ s, (MapB s).2 true = Oc s.1 + Po (s.2 true))

include ReadFCompact ReadFIncoming ReadFOutgoing ReadBOriginal ReadBIncoming ReadBOutgoing

theorem left (s : (A × ((b : Bool) → B b)))
    (diag0 : Af (Cf s.1) + (Ai (Gi s.1) + Ao (Go s.1)) = s.1)
    (mix0 : Af (Cg (s.2 false,s.2 true)) = Ai (Fi (s.2 false)) + Ao (Fo (s.2 true)))
    (diag1 : Bc (Cg (s.2 false,s.2 true)) + Pi (Fi (s.2 false)) = s.2 false)
    (mix1 : Bc (Cf s.1) = Pi (Gi s.1))
    (diag2 : Oc (Cg (s.2 false,s.2 true)) + Po (Fo (s.2 true)) = s.2 true)
    (mix2 : Oc (Cf s.1) = Po (Go s.1)) : MapB (MapF s) = s := by
  let image : (W × ((b : Bool) → Y b)) := MapF s
  have hCompact := ReadFCompact s
  have hIncoming := ReadFIncoming s
  have hOutgoing := ReadFOutgoing s
  apply Prod.ext
  · have hFirst := congrArg₂ (fun c : W => fun i : Y false =>
        Af c-Ai i) hCompact hIncoming
    have hSecond := congrArg₂ (fun a : A => fun o : Y true =>
        a-Ao o) hFirst hOutgoing
    have hBlock := minus_original Cf Cg Af Gi Go Ai Ao Fi Fo s.1 (s.2 false) (s.2 true) diag0 mix0
    exact (ReadBOriginal image).trans (hSecond.trans hBlock)
  · funext side
    cases side with
    | false =>
      have hRead := congrArg₂ (fun c : W => fun i : Y false =>
        (show B false from Bc c)+(show B false from Pi i))
          hCompact hIncoming
      have hBlock := minus_incoming Cf Cg Gi Fi Pi Bc s.1 (s.2 false) (s.2 true) diag1 mix1
      exact (ReadBIncoming image).trans (hRead.trans hBlock)
    | true =>
      have hRead := congrArg₂ (fun c : W => fun o : Y true =>
        (show B true from Oc c)+(show B true from Po o))
          hCompact hOutgoing
      have hBlock := minus_outgoing Cf Cg Go Fo Po Oc s.1 (s.2 false) (s.2 true) diag2 mix2
      exact (ReadBOutgoing image).trans (hRead.trans hBlock)

theorem right (s : (W × ((b : Bool) → Y b)))
    (diag0 : Cf (Af s.1) + Cg (Bc s.1, Oc s.1) = s.1)
    (mix0 : Cf (Ai (s.2 false)) + Cf (Ao (s.2 true)) = Cg (Pi (s.2 false),Po (s.2 true)))
    (diag1 : Gi (Ai (s.2 false)) + Fi (Pi (s.2 false)) = s.2 false)
    (mix1 : Gi (Af s.1) = Fi (Bc s.1)) (cross1 : Gi (Ao (s.2 true)) = 0)
    (diag2 : Go (Ao (s.2 true)) + Fo (Po (s.2 true)) = s.2 true)
    (mix2 : Go (Af s.1) = Fo (Oc s.1)) (cross2 : Go (Ai (s.2 false)) = 0) :
    MapF (MapB s) = s := by
  let preimage : (A × ((b : Bool) → B b)) := MapB s
  have hOriginal := ReadBOriginal s
  have hIncoming := ReadBIncoming s
  have hOutgoing := ReadBOutgoing s
  apply Prod.ext
  · have hCaps := congrArg₂ (fun i : B false => fun o : B true =>
        Cg (i,o)) hIncoming hOutgoing
    have hRead := congrArg₂ (fun a : A => fun c : W =>
        (show W from Cf a)+c) hOriginal hCaps
    have hBlock := plus_compact Cf Cg Af Ai Ao Pi Po Bc Oc s.1 (s.2 false) (s.2 true) diag0 mix0
    exact (ReadFCompact preimage).trans (hRead.trans hBlock)
  · funext side
    cases side with
    | false =>
      have hRead := congrArg₂ (fun a : A => fun i : B false =>
        -(show Y false from Gi a)+(show Y false from Fi i))
          hOriginal hIncoming
      have hBlock := plus_incoming Af Gi Ai Ao Fi Pi Bc s.1 (s.2 false) (s.2 true) diag1 mix1 cross1
      exact (ReadFIncoming preimage).trans (hRead.trans hBlock)
    | true =>
      have hRead := congrArg₂ (fun a : A => fun o : B true =>
        -(show Y true from Go a)+(show Y true from Fo o))
          hOriginal hOutgoing
      have hBlock := plus_outgoing Af Go Ai Ao Fo Po Oc s.1 (s.2 false) (s.2 true) diag2 mix2 cross2
      exact (ReadFOutgoing preimage).trans (hRead.trans hBlock)

end Knot036.SourceBlocks
