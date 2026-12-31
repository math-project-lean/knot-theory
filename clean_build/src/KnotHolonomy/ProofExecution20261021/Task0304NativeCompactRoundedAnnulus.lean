import KnotHolonomy.ProofExecution20261021.Task0304NativeRoundedCylinderImmersion
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.NormNum

noncomputable section

open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304NativeCompactRoundedAnnulus

open Set Manifold IsManifold
open KnotHolonomy.Dots.SharedGeometry

private theorem native_annulus_inclusion_derivative_injective
    [Fact ((-1 : ℝ) < 1)] (p : Circle × ↥(Set.Icc (-1 : ℝ) 1)) :
    Function.Injective
      (mfderiv ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓘(ℝ)))
        (fun a : Circle × ↥(Set.Icc (-1 : ℝ) 1) => (a.1, a.2.val)) p) := by
  have hcoe : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞
      (fun t : ↥(Set.Icc (-1 : ℝ) 1) => t.val) :=
    contMDiff_subtypeVal_Icc
  have hid : MDifferentiableAt (𝓡 1) (𝓡 1) (@id Circle) p.1 :=
    mdifferentiableAt_id
  have hcoed : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ)
      (fun t : ↥(Set.Icc (-1 : ℝ) 1) => t.val) p.2 :=
    (hcoe p.2).mdifferentiableAt (by simp)
  have hcoeinj : Function.Injective
      (mfderiv (𝓡∂ 1) 𝓘(ℝ)
        (fun t : ↥(Set.Icc (-1 : ℝ) 1) => t.val) p.2) :=
    (isImmersionOfComplement_subtypeVal_Icc
      (x := (-1 : ℝ)) (y := (1 : ℝ)) (n := ∞)).mfderiv_injective (by simp) p.2
  have hfun :
      (fun a : Circle × ↥(Set.Icc (-1 : ℝ) 1) => (a.1, a.2.val)) =
        Prod.map (@id Circle) (fun t : ↥(Set.Icc (-1 : ℝ) 1) => t.val) := by
    funext a
    rcases a with ⟨z, t⟩
    rfl
  rw [hfun, mfderiv_prodMap hid hcoed, mfderiv_id]
  intro a b hab
  have hfst := congrArg Prod.fst hab
  have hsnd := congrArg Prod.snd hab
  exact Prod.ext hfst (hcoeinj hsnd)

theorem native_compact_rounded_annulus_embedding
    (H : Circle × ℝ → E4)
    (hH : ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ H)
    (hinj : Function.Injective H)
    (hD : ∀ p : Circle × ℝ,
      Function.Injective
        (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) H p)) :
  letI : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  let A := Circle × ↥(Set.Icc (-1 : ℝ) 1)
  let F : A → E4 := fun p => H (p.1, p.2.val)
  ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) ∞ F ∧
    Topology.IsEmbedding F ∧
    ∀ p : A,
      Function.Injective
        (mfderiv ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, E4) F p) := by
  classical
  let _ : Fact ((-1 : ℝ) < 1) := ⟨by norm_num⟩
  let A := Circle × ↥(Set.Icc (-1 : ℝ) 1)
  let F : A → E4 := fun p => H (p.1, p.2.val)
  let IA := (𝓡 1).prod (𝓡∂ 1)
  let IC := (𝓡 1).prod (𝓘(ℝ))
  let i : A → Circle × ℝ := fun p => (p.1, p.2.val)
  have hi : ContMDiff IA IC ∞ i :=
    contMDiff_id.prodMap (contMDiff_subtypeVal_Icc (n := ∞))
  have hF : ContMDiff IA 𝓘(ℝ, E4) ∞ F := hH.comp hi
  have hiinj : Function.Injective i := by
    intro a b hab
    have hfst := congrArg Prod.fst hab
    have hsnd := congrArg Prod.snd hab
    exact Prod.ext hfst (Subtype.ext hsnd)
  have hFinj : Function.Injective F := by
    intro a b hab
    exact hiinj (hinj hab)
  let _ : CompactSpace A := inferInstance
  have hclosed : Topology.IsClosedEmbedding F :=
    hF.continuous.isClosedEmbedding hFinj
  refine ⟨hF, hclosed.isEmbedding, ?_⟩
  intro p
  have hiAt : MDifferentiableAt IA IC i p :=
    (hi p).mdifferentiableAt (by simp)
  have hHAt : MDifferentiableAt IC 𝓘(ℝ, E4) H (i p) :=
    (hH (i p)).mdifferentiableAt (by simp)
  have hchain : mfderiv IA 𝓘(ℝ, E4) F p =
      (mfderiv IC 𝓘(ℝ, E4) H (i p)).comp (mfderiv IA IC i p) :=
    mfderiv_comp (I := IA) (I' := IC) (I'' := 𝓘(ℝ, E4))
      (f := i) (g := H) p hHAt hiAt
  intro a b hab
  rw [hchain] at hab
  exact (native_annulus_inclusion_derivative_injective p) ((hD (i p)) hab)

end KnotHolonomy.ProofExecution20261021.Task0304NativeCompactRoundedAnnulus
