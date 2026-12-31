import KnotHolonomy.ProofExecution20261021.Task0304OriginalSliceJointCollarImmersionNeighborhood
import Mathlib.Geometry.Manifold.Instances.Icc
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Analysis.Calculus.Deriv.Basic

noncomputable section

open scoped Manifold ContDiff Topology

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 20000

namespace KnotHolonomy.ProofExecution20261021.Task0304NativeRoundedCylinderImmersion

open Set Manifold IsManifold
open KnotHolonomy.Dots.SharedGeometry

private theorem native_interval_lift_smooth
    (eps : ℝ) [Fact (0 < eps)] (f : ℝ → ↥(Set.Icc (0 : ℝ) eps))
    (hf : ContDiff ℝ ∞ (fun r : ℝ => (f r).val)) :
    ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ f := by
  have hcont : Continuous f := by
    change Continuous (fun r : ℝ =>
      (⟨(f r).val, (f r).property⟩ : ↥(Set.Icc (0 : ℝ) eps)))
    exact hf.continuous.subtype_mk (fun r => (f r).property)
  apply (contMDiff_iff_comp_subtypeVal_Icc
    (I := 𝓘(ℝ)) (n := ∞) (f := f)).2
  exact ⟨hcont, hf.contMDiff⟩

private theorem real_curve_native_derivative_injective
    (c : ℝ → ℝ × ℝ) (r : ℝ) (hne : deriv c r ≠ 0) :
    Function.Injective (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) c r) := by
  have hf : Function.Injective (fderiv ℝ c r) := by
    intro a b hab
    have hzero : (a - b) • deriv c r = 0 := by
      rw [sub_smul, ← fderiv_eq_smul_deriv a, ← fderiv_eq_smul_deriv b, hab, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_right hne)
  rw [mfderiv_eq_fderiv]
  intro a b hab
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) r).injective
  apply hf
  apply (NormedSpace.fromTangentSpace (𝕜 := ℝ) (c r)).symm.injective
  exact hab

private theorem identity_product_curve_derivative_injective
    (c : ℝ → ℝ × ℝ) (hc : ContDiff ℝ ∞ c)
    (hne : ∀ r : ℝ, deriv c r ≠ 0) (p : Circle × ℝ) :
    Function.Injective
      (mfderiv ((𝓡 1).prod (𝓘(ℝ))) ((𝓡 1).prod (𝓘(ℝ, ℝ × ℝ)))
        (Prod.map (@id Circle) c) p) := by
  have hcm : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ c := hc.contMDiff
  have hid : MDifferentiableAt (𝓡 1) (𝓡 1) (@id Circle) p.1 :=
    mdifferentiableAt_id
  have hcd : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) c p.2 :=
    (hcm p.2).mdifferentiableAt (by simp)
  have hm :
      mfderiv ((𝓡 1).prod (𝓘(ℝ))) ((𝓡 1).prod (𝓘(ℝ, ℝ × ℝ)))
        (Prod.map (@id Circle) c) p =
      (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 1) p.1)).prodMap
        (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) c p.2) := by
    simpa only [mfderiv_id] using (mfderiv_prodMap hid hcd)
  rw [hm]
  intro a b hab
  have hfst := congrArg Prod.fst hab
  have hsnd := congrArg Prod.snd hab
  exact Prod.ext hfst ((real_curve_native_derivative_injective c p.2 (hne p.2)) hsnd)

theorem native_rounded_cylinder_immersion
    (epsF epsS : ℝ) [hF : Fact (0 < epsF)] [hS : Fact (0 < epsS)] :
  let IF := ↥(Set.Icc (0 : ℝ) epsF)
  let IS := ↥(Set.Icc (0 : ℝ) epsS)
  let ID := (𝓡 1).prod ((𝓘(ℝ)).prod ((𝓡∂ 1).prod (𝓡∂ 1)))
  ∀ (cF : ℝ → IF) (cS : ℝ → IS)
    (J : Circle × (ℝ × (IF × IS)) → E4)
    (U : Set (Circle × (ℝ × (IF × IS)))),
    let c : ℝ → ℝ × ℝ := fun r => ((cF r).val, (cS r).val)
    let Gamma : Circle × ℝ → Circle × (ℝ × (IF × IS)) :=
      fun p => (p.1, (0, (cF p.2, cS p.2)))
    ContDiff ℝ ∞ c →
    Function.Injective c →
    (∀ r : ℝ, deriv c r ≠ 0) →
    ContMDiff ID 𝓘(ℝ, E4) ∞ J →
    Set.InjOn J U →
    (∀ p : Circle × ℝ, Gamma p ∈ U) →
    (∀ p : Circle × ℝ,
      Function.Bijective (mfderiv ID 𝓘(ℝ, E4) J (Gamma p))) →
    let H : Circle × ℝ → E4 := fun p => J (Gamma p)
    ContMDiff ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) ∞ H ∧
      Function.Injective H ∧
      ∀ p : Circle × ℝ,
        Function.Injective
          (mfderiv ((𝓡 1).prod (𝓘(ℝ))) 𝓘(ℝ, E4) H p) := by
  classical
  intro IF IS ID cF cS J U c Gamma hc hcinj hcprime hJ hJinj hmem hBij H
  let IC := (𝓡 1).prod (𝓘(ℝ))
  let IL := (𝓡 1).prod (𝓘(ℝ, ℝ × ℝ))
  have hcF : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ cF :=
    native_interval_lift_smooth epsF cF hc.fst
  have hcS : ContMDiff 𝓘(ℝ) (𝓡∂ 1) ∞ cS :=
    native_interval_lift_smooth epsS cS hc.snd
  have hGamma : ContMDiff IC ID ∞ Gamma := by
    have hF : ContMDiff IC (𝓡∂ 1) ∞ (fun p : Circle × ℝ => cF p.2) :=
      hcF.comp contMDiff_snd
    have hS : ContMDiff IC (𝓡∂ 1) ∞ (fun p : Circle × ℝ => cS p.2) :=
      hcS.comp contMDiff_snd
    have hzero : ContMDiff IC 𝓘(ℝ) ∞ (fun _ : Circle × ℝ => (0 : ℝ)) :=
      contMDiff_const
    exact contMDiff_fst.prodMk (hzero.prodMk (hF.prodMk hS))
  let L : Circle × (ℝ × (IF × IS)) → Circle × (ℝ × ℝ) :=
    fun a => (a.1, ((a.2.2.1 : ℝ), (a.2.2.2 : ℝ)))
  have hL : ContMDiff ID IL ∞ L := by
    have hpair : ContMDiff ID ((𝓡∂ 1).prod (𝓡∂ 1)) ∞
        (fun a : Circle × (ℝ × (IF × IS)) => a.2.2) :=
      contMDiff_snd.snd
    have hF : ContMDiff ID 𝓘(ℝ) ∞
        (fun a : Circle × (ℝ × (IF × IS)) => (a.2.2.1 : ℝ)) :=
      (contMDiff_subtypeVal_Icc (n := ∞)).comp hpair.fst
    have hS : ContMDiff ID 𝓘(ℝ) ∞
        (fun a : Circle × (ℝ × (IF × IS)) => (a.2.2.2 : ℝ)) :=
      (contMDiff_subtypeVal_Icc (n := ∞)).comp hpair.snd
    exact contMDiff_fst.prodMk (hF.prodMk_space hS)
  have hLGfun : L ∘ Gamma = Prod.map (@id Circle) c := by
    funext p
    rfl
  have hGammaD : ∀ p : Circle × ℝ,
      Function.Injective (mfderiv IC ID Gamma p) := by
    intro p
    have hGAt : MDifferentiableAt IC ID Gamma p :=
      (hGamma p).mdifferentiableAt (by simp)
    have hLAt : MDifferentiableAt ID IL L (Gamma p) :=
      (hL (Gamma p)).mdifferentiableAt (by simp)
    have hchain : mfderiv IC IL (L ∘ Gamma) p =
        (mfderiv ID IL L (Gamma p)).comp (mfderiv IC ID Gamma p) :=
      mfderiv_comp (I := IC) (I' := ID) (I'' := IL)
        (f := Gamma) (g := L) p hLAt hGAt
    have hprod : Function.Injective (mfderiv IC IL (L ∘ Gamma) p) := by
      rw [hLGfun]
      exact identity_product_curve_derivative_injective c hc hcprime p
    rw [hchain] at hprod
    intro a b hab
    exact hprod (congrArg (mfderiv ID IL L (Gamma p)) hab)
  have hGammaInj : Function.Injective Gamma := by
    intro a b hab
    have hz := congrArg Prod.fst hab
    have hr : c a.2 = c b.2 :=
      congrArg (fun d : Circle × (ℝ × (IF × IS)) =>
        ((d.2.2.1 : ℝ), (d.2.2.2 : ℝ))) hab
    exact Prod.ext hz (hcinj hr)
  refine ⟨hJ.comp hGamma, ?_, ?_⟩
  · intro a b hab
    exact hGammaInj (hJinj (hmem a) (hmem b) hab)
  · intro p
    have hGAt : MDifferentiableAt IC ID Gamma p :=
      (hGamma p).mdifferentiableAt (by simp)
    have hJAt : MDifferentiableAt ID 𝓘(ℝ, E4) J (Gamma p) :=
      (hJ (Gamma p)).mdifferentiableAt (by simp)
    have hchain : mfderiv IC 𝓘(ℝ, E4) H p =
        (mfderiv ID 𝓘(ℝ, E4) J (Gamma p)).comp (mfderiv IC ID Gamma p) :=
      mfderiv_comp (I := IC) (I' := ID) (I'' := 𝓘(ℝ, E4))
        (f := Gamma) (g := J) p hJAt hGAt
    intro a b hab
    rw [hchain] at hab
    exact (hGammaD p) ((hBij p).injective hab)

end KnotHolonomy.ProofExecution20261021.Task0304NativeRoundedCylinderImmersion
