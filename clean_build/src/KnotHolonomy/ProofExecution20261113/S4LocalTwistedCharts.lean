import KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
import KnotHolonomy.FullContracts20261013.ASDSectors
import Mathlib.Analysis.InnerProductSpace.TensorProduct
import Mathlib.Topology.VectorBundle.Basic

noncomputable section
open Set Function Bundle Manifold
open scoped Topology Manifold ContDiff TensorProduct InnerProductSpace
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false

namespace KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles
universe u

-- BEGIN: source draft; not a pass marker.

abbrev TensorModel : Type :=
  H2 ⊗[ℂ] ASDSectors.SU2Model

local instance : InnerProductSpace ℂ H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)

abbrev TwistedPlus : ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), S4 → Type u :=
  fun E p => NativePlus p ⊗[ℂ] E.Fiber p

abbrev TwistedMinus : ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), S4 → Type u :=
  fun E p => NativeMinus p ⊗[ℂ] E.Fiber p

abbrev fundamentalChart : ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), S4 → Bundle.Trivialization ASDSectors.SU2Model (Bundle.TotalSpace.proj : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber → S4) :=
  fun E a => FiberBundle.trivializationAt ASDSectors.SU2Model E.Fiber a

abbrev plusChart : S4 → Bundle.Trivialization H2 (Bundle.TotalSpace.proj : Bundle.TotalSpace H2 NativePlus → S4) :=
  fun a => FiberBundle.trivializationAt H2 NativePlus a

def plusBase : ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), S4 → S4 → Set S4 :=
  fun E a b => (plusChart a).baseSet ∩ (fundamentalChart E b).baseSet

def plusEquiv : ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), (a b p : S4) → (hp : p ∈ plusBase E a b) → (TwistedPlus E p ≃L[ℂ] TensorModel) :=
  fun E a b p hp => TensorProduct.congrL
    ((plusChart a).continuousLinearEquivAt ℂ p hp.1)
    ((fundamentalChart E b).continuousLinearEquivAt ℂ p hp.2)

abbrev minusChart : S4 → Bundle.Trivialization H2 (Bundle.TotalSpace.proj : Bundle.TotalSpace H2 NativeMinus → S4) :=
  fun a => FiberBundle.trivializationAt H2 NativeMinus a

def minusBase : ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), S4 → S4 → Set S4 :=
  fun E a b => (minusChart a).baseSet ∩ (fundamentalChart E b).baseSet

def minusEquiv : ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4), (a b p : S4) → (hp : p ∈ minusBase E a b) → (TwistedMinus E p ≃L[ℂ] TensorModel) :=
  fun E a b p hp => TensorProduct.congrL
    ((minusChart a).continuousLinearEquivAt ℂ p hp.1)
    ((fundamentalChart E b).continuousLinearEquivAt ℂ p hp.2)

run_cmd do let e ← IO.getStderr; e.putStrLn "B128:DATA_END:NOT_PASS"; e.flush

theorem plus_equiv_values :
  (fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ plusBase E a b) => plusEquiv E a b p hp) =
  (fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ plusBase E a b) =>
    TensorProduct.congrL ((plusChart a).continuousLinearEquivAt ℂ p hp.1)
      ((fundamentalChart E b).continuousLinearEquivAt ℂ p hp.2)) := by
  rfl

theorem plus_equiv_tmul :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ plusBase E a b), ∀ (s : NativePlus p) (v : E.Fiber p),
  plusEquiv E a b p hp (s ⊗ₜ[ℂ] v) =
    ((plusChart a) (⟨p, s⟩ : Bundle.TotalSpace H2 NativePlus)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (⟨p, v⟩ : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber)).2 := by
  intros
  rfl

theorem plus_equiv_symm_tmul :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ plusBase E a b), ∀ (x : H2) (y : ASDSectors.SU2Model),
  (plusEquiv E a b p hp).symm (x ⊗ₜ[ℂ] y) =
    (plusChart a).symm p x ⊗ₜ[ℂ] (fundamentalChart E b).symm p y := by
  intros
  rfl

theorem plus_equiv_inverse_laws :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ plusBase E a b), (∀ z : TwistedPlus E p, (plusEquiv E a b p hp).symm (plusEquiv E a b p hp z) = z) ∧
  (∀ z : TensorModel, plusEquiv E a b p hp ((plusEquiv E a b p hp).symm z) = z) := by
  intro E a b p hp
  exact ⟨(plusEquiv E a b p hp).symm_apply_apply, (plusEquiv E a b p hp).apply_symm_apply⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B128:PLUS_OVERLAP:NOT_PASS"; e.flush

theorem plus_overlap_whole :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 p : S4) (hp : p ∈ plusBase E a b) (hp2 : p ∈ plusBase E a2 b2), (((plusEquiv E a b p hp).symm.trans (plusEquiv E a2 b2 p hp2)).toContinuousLinearMap) =
  TensorProduct.mapL
    (((plusChart a).coordChangeL ℂ (plusChart a2) p) : H2 →L[ℂ] H2)
    (((fundamentalChart E b).coordChangeL ℂ (fundamentalChart E b2) p) : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model) := by
  intro E a b a2 b2 p hp hp2
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    change plusEquiv E a2 b2 p hp2 ((plusEquiv E a b p hp).symm (x ⊗ₜ[ℂ] y)) = _
    rw [plus_equiv_symm_tmul, plus_equiv_tmul, TensorProduct.mapL_tmul]
    change _ = ((plusChart a).coordChangeL ℂ (plusChart a2) p x) ⊗ₜ[ℂ]
      ((fundamentalChart E b).coordChangeL ℂ (fundamentalChart E b2) p y)
    rw [(plusChart a).coordChangeL_apply (R := ℂ) (plusChart a2) ⟨hp.1, hp2.1⟩,
      (fundamentalChart E b).coordChangeL_apply (R := ℂ) (fundamentalChart E b2) ⟨hp.2, hp2.2⟩]
  | add z w hz hw => simp only [map_add, hz, hw]

theorem plus_overlap_tmul :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 p : S4) (hp : p ∈ plusBase E a b) (hp2 : p ∈ plusBase E a2 b2), ∀ (x : H2) (y : ASDSectors.SU2Model),
  plusEquiv E a2 b2 p hp2 ((plusEquiv E a b p hp).symm (x ⊗ₜ[ℂ] y)) =
    ((plusChart a).coordChangeL ℂ (plusChart a2) p x) ⊗ₜ[ℂ]
      ((fundamentalChart E b).coordChangeL ℂ (fundamentalChart E b2) p y) := by
  intro E a b a2 b2 p hp hp2 x y
  have h := congrArg (fun f : TensorModel →L[ℂ] TensorModel => f (x ⊗ₜ[ℂ] y))
    (plus_overlap_whole E a b a2 b2 p hp hp2)
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    TensorProduct.mapL_tmul] using h

theorem plus_intrinsic_inner :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (s t : NativePlus p) (v w : E.Fiber p),
  inner ℂ (s ⊗ₜ[ℂ] v : TwistedPlus E p) (t ⊗ₜ[ℂ] w) =
    inner ℂ s t * inner ℂ v w := by
  intro E p s t v w
  exact TensorProduct.inner_tmul ℂ s t v w

theorem plus_intrinsic_norm :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (s : NativePlus p) (v : E.Fiber p),
  ‖(s ⊗ₜ[ℂ] v : TwistedPlus E p)‖ = ‖s‖ * ‖v‖ := by
  intro E p s v
  exact TensorProduct.norm_tmul s v

theorem plus_base_cover :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4), p ∈ plusBase E p p := by
  intro E p
  exact ⟨FiberBundle.mem_baseSet_trivializationAt H2 NativePlus p,
    FiberBundle.mem_baseSet_trivializationAt ASDSectors.SU2Model E.Fiber p⟩

theorem plus_base_open :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4), IsOpen (plusBase E a b) := by
  intro E a b
  exact (plusChart a).open_baseSet.inter (fundamentalChart E b).open_baseSet

run_cmd do let e ← IO.getStderr; e.putStrLn "B128:PLUS_END:NOT_PASS"; e.flush

theorem minus_equiv_values :
  (fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ minusBase E a b) => minusEquiv E a b p hp) =
  (fun (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ minusBase E a b) =>
    TensorProduct.congrL ((minusChart a).continuousLinearEquivAt ℂ p hp.1)
      ((fundamentalChart E b).continuousLinearEquivAt ℂ p hp.2)) := by
  rfl

theorem minus_equiv_tmul :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ minusBase E a b), ∀ (s : NativeMinus p) (v : E.Fiber p),
  minusEquiv E a b p hp (s ⊗ₜ[ℂ] v) =
    ((minusChart a) (⟨p, s⟩ : Bundle.TotalSpace H2 NativeMinus)).2 ⊗ₜ[ℂ]
      ((fundamentalChart E b) (⟨p, v⟩ : Bundle.TotalSpace ASDSectors.SU2Model E.Fiber)).2 := by
  intros
  rfl

theorem minus_equiv_symm_tmul :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ minusBase E a b), ∀ (x : H2) (y : ASDSectors.SU2Model),
  (minusEquiv E a b p hp).symm (x ⊗ₜ[ℂ] y) =
    (minusChart a).symm p x ⊗ₜ[ℂ] (fundamentalChart E b).symm p y := by
  intros
  rfl

theorem minus_equiv_inverse_laws :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b p : S4) (hp : p ∈ minusBase E a b), (∀ z : TwistedMinus E p, (minusEquiv E a b p hp).symm (minusEquiv E a b p hp z) = z) ∧
  (∀ z : TensorModel, minusEquiv E a b p hp ((minusEquiv E a b p hp).symm z) = z) := by
  intro E a b p hp
  exact ⟨(minusEquiv E a b p hp).symm_apply_apply, (minusEquiv E a b p hp).apply_symm_apply⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B128:MINUS_OVERLAP:NOT_PASS"; e.flush

theorem minus_overlap_whole :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 p : S4) (hp : p ∈ minusBase E a b) (hp2 : p ∈ minusBase E a2 b2), (((minusEquiv E a b p hp).symm.trans (minusEquiv E a2 b2 p hp2)).toContinuousLinearMap) =
  TensorProduct.mapL
    (((minusChart a).coordChangeL ℂ (minusChart a2) p) : H2 →L[ℂ] H2)
    (((fundamentalChart E b).coordChangeL ℂ (fundamentalChart E b2) p) : ASDSectors.SU2Model →L[ℂ] ASDSectors.SU2Model) := by
  intro E a b a2 b2 p hp hp2
  ext z
  induction z using TensorProduct.inductionOn with
  | tmul x y =>
    change minusEquiv E a2 b2 p hp2 ((minusEquiv E a b p hp).symm (x ⊗ₜ[ℂ] y)) = _
    rw [minus_equiv_symm_tmul, minus_equiv_tmul, TensorProduct.mapL_tmul]
    change _ = ((minusChart a).coordChangeL ℂ (minusChart a2) p x) ⊗ₜ[ℂ]
      ((fundamentalChart E b).coordChangeL ℂ (fundamentalChart E b2) p y)
    rw [(minusChart a).coordChangeL_apply (R := ℂ) (minusChart a2) ⟨hp.1, hp2.1⟩,
      (fundamentalChart E b).coordChangeL_apply (R := ℂ) (fundamentalChart E b2) ⟨hp.2, hp2.2⟩]
  | add z w hz hw => simp only [map_add, hz, hw]

theorem minus_overlap_tmul :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b a2 b2 p : S4) (hp : p ∈ minusBase E a b) (hp2 : p ∈ minusBase E a2 b2), ∀ (x : H2) (y : ASDSectors.SU2Model),
  minusEquiv E a2 b2 p hp2 ((minusEquiv E a b p hp).symm (x ⊗ₜ[ℂ] y)) =
    ((minusChart a).coordChangeL ℂ (minusChart a2) p x) ⊗ₜ[ℂ]
      ((fundamentalChart E b).coordChangeL ℂ (fundamentalChart E b2) p y) := by
  intro E a b a2 b2 p hp hp2 x y
  have h := congrArg (fun f : TensorModel →L[ℂ] TensorModel => f (x ⊗ₜ[ℂ] y))
    (minus_overlap_whole E a b a2 b2 p hp hp2)
  simpa only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    TensorProduct.mapL_tmul] using h

theorem minus_intrinsic_inner :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (s t : NativeMinus p) (v w : E.Fiber p),
  inner ℂ (s ⊗ₜ[ℂ] v : TwistedMinus E p) (t ⊗ₜ[ℂ] w) =
    inner ℂ s t * inner ℂ v w := by
  intro E p s t v w
  exact TensorProduct.inner_tmul ℂ s t v w

theorem minus_intrinsic_norm :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4) (s : NativeMinus p) (v : E.Fiber p),
  ‖(s ⊗ₜ[ℂ] v : TwistedMinus E p)‖ = ‖s‖ * ‖v‖ := by
  intro E p s v
  exact TensorProduct.norm_tmul s v

theorem minus_base_cover :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (p : S4), p ∈ minusBase E p p := by
  intro E p
  exact ⟨FiberBundle.mem_baseSet_trivializationAt H2 NativeMinus p,
    FiberBundle.mem_baseSet_trivializationAt ASDSectors.SU2Model E.Fiber p⟩

theorem minus_base_open :
  ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4) (a b : S4), IsOpen (minusBase E a b) := by
  intro E a b
  exact (minusChart a).open_baseSet.inter (fundamentalChart E b).open_baseSet

run_cmd do let e ← IO.getStderr; e.putStrLn "B128:MINUS_END:NOT_PASS"; e.flush

theorem twisted_fiber_values :
  (TwistedPlus : ASDSectors.NativeSU2Bundle.{u} S4 → S4 → Type u) =
    (fun E p => NativePlus p ⊗[ℂ] E.Fiber p) ∧
  (TwistedMinus : ASDSectors.NativeSU2Bundle.{u} S4 → S4 → Type u) =
    (fun E p => NativeMinus p ⊗[ℂ] E.Fiber p) := by
  exact ⟨rfl, rfl⟩

run_cmd do let e ← IO.getStderr; e.putStrLn "B128:SOURCE_EOF:NOT_PASS"; e.flush

-- EOF: source draft; not a pass marker.
end KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts

-- Restore the same original H4 dictionary for appended contract checks.
local instance : InnerProductSpace ℂ KnotHolonomy.ProofExecution20261113.S4NativeSpinBundles.H4 :=
  PiLp.innerProductSpace (fun _ : Fin 2 ⊕ Fin 2 => ℂ)
