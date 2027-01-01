import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC07WithinIntegralSmooth
import KnotHolonomy.ContractRevision20261117.SourceForward0306.Finitecap.SC11LinearPullbackNaturality
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Banach
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option maxHeartbeats 400000
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
open ContinuousAlternatingMap
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

theorem prismK_within_smooth {S : Set X} (hS : IsCompact S) (hcv : Convex ℝ S)
    (hD : UniqueDiffOn ℝ S) (k : ℕ) (A : X × ℝ → TimeForms (X := X) (k+1))
    (hA : ContDiffOn ℝ ∞ A (subSlab S)) :
    ContDiffOn ℝ ∞ (prismK k A) S := by
  exact paramIntegral_smooth hS hcv hD ((contractTime (X := X) k) ∘ A)
    ((contractTime (X := X) k).contDiff.comp_contDiffOn hA)

theorem prismK_within_signed {S : Set X} (hS : IsCompact S) (hcv : Convex ℝ S)
    (hD : UniqueDiffOn ℝ S) (k : ℕ) (A : X × ℝ → TimeForms (X := X) (k+1))
    (hA : ContDiffOn ℝ ∞ A (subSlab S)) {x : X} (hx : x ∈ S) :
    extDerivWithin (prismK k A) S x +
       prismK (k+1) (extDerivWithin A (subSlab S)) x =
      restrictTime (k+1) (A (x,1)) - restrictTime (k+1) (A (x,0)) := by
  letI : NormedAddCommGroup (X →L[ℝ] BaseForms (X := X) k) := inferInstance
  let inl := ContinuousLinearMap.inl ℝ X ℝ
  let D := fun t : ℝ => fderivWithin ℝ A (subSlab S) (x,t)
  let G := (contractTime (X := X) k) ∘ A
  let DH := fun t : ℝ => (contractTime (X := X) k).comp ((D t).comp inl)
  let KAlt : (X →L[ℝ] BaseForms (X := X) k) →L[ℝ] BaseForms (X := X) (k+1) :=
    alternatizeUncurryFinCLM (𝕜 := ℝ) (E := X) (F := ℂ) (n := k)
  let FAlt := alternatizeUncurryFinCLM (𝕜 := ℝ) (E := X × ℝ) (F := ℂ) (n := k+1)
  have hprod : UniqueDiffOn ℝ (subSlab S) := hD.prod uniqueDiffOn_univ
  have hG : ContDiffOn ℝ ∞ G (subSlab S) :=
    (contractTime (X := X) k).contDiff.comp_contDiffOn hA
  have hDt (t : ℝ) : HasFDerivWithinAt A (D t) (subSlab S) (x,t) :=
    (hA.differentiableOn (by simp) (x,t) ⟨hx,mem_univ _⟩).hasFDerivWithinAt
  have hD' : Continuous D := continuousOn_univ.mp
    ((hA.fderivWithin hprod (m := ∞) (by simp)).continuousOn.comp
      (continuousOn_const.prodMk continuousOn_id) (fun _ _ => ⟨hx,mem_univ _⟩))
  have hDH : Continuous DH := continuous_const.clm_comp (hD'.clm_comp continuous_const)
  have hIntDH : IntervalIntegrable DH volume 0 1 := hDH.intervalIntegrable 0 1
  have hEq t : horizontalDerivative S G (x,t) = DH t := by
    have hc := (contractTime (X := X) k).hasFDerivAt.comp_hasFDerivWithinAt (x,t) (hDt t)
    change (fderivWithin ℝ G (subSlab S) (x,t)).comp inl = _
    rw [show fderivWithin ℝ G (subSlab S) (x,t) =
      (contractTime (X := X) k).comp (D t) from hc.fderivWithin (hprod _ ⟨hx,mem_univ _⟩)]
    rfl
  have hKD : fderivWithin ℝ (prismK k A) S x = ∫ t in (0:ℝ)..1, DH t := by
    have h := (paramIntegral_hasFDerivWithin hS hcv hD G hG hx).fderivWithin (hD x hx)
    change fderivWithin ℝ (prismK k A) S x = _ at h
    simpa only [hEq] using h
  have hDK : extDerivWithin (prismK k A) S x = ∫ t in (0:ℝ)..1, KAlt (DH t) := by
    change KAlt (fderivWithin ℝ (prismK k A) S x) = _
    rw [hKD]
    set_option backward.isDefEq.respectTransparency false in
      exact (ContinuousLinearMap.intervalIntegral_comp_comm (𝕜 := ℝ) KAlt hIntDH).symm
  have hKc : Continuous (fun t : ℝ => contractTime (k+1) (FAlt (D t))) :=
    (contractTime (k+1)).continuous.comp (FAlt.continuous.comp hD')
  rw [hDK]
  change _ + (∫ t in (0:ℝ)..1, contractTime (k+1) (FAlt (D t))) = _
  have hAddInt := intervalIntegral.integral_add (μ := volume) (f := fun t => KAlt (DH t)) (g := fun t => contractTime (k+1) (FAlt (D t)))
    ((KAlt.continuous.comp hDH).intervalIntegrable 0 1) (hKc.intervalIntegrable 0 1)
  rw [← hAddInt]
  have hp (t : ℝ) : KAlt (DH t) + contractTime (k+1) (FAlt (D t)) =
      restrictTime (k+1) (D t (0,1)) := by
    have hAlt := SC11.pull_alt inl (SC11.insertT.comp (D t))
    have hAdd := congrArg (restrictTime (X := X) (k+1)) (SC11.cartan_algebra (D t))
    change KAlt (DH t) = restrictTime (k+1) (alternatizeUncurryFin (SC11.insertT.comp (D t))) at hAlt
    rw [hAlt]
    have hF : FAlt (D t) = alternatizeUncurryFin (D t) := rfl
    rw [hF]
    simpa only [map_add, contractTime, ContinuousLinearMap.comp_apply] using hAdd
  simp_rw [hp]
  let g := fun t : ℝ => restrictTime (k+1) (A (x,t))
  have hg (t : ℝ) : HasDerivAt g (restrictTime (k+1) (D t (0,1))) t := by
    have ht : HasDerivAt (fun t : ℝ => (x,t)) (0,1) t := by
      simpa using ((hasFDerivAt_const x t).prodMk (hasFDerivAt_id t)).hasDerivAt
    have hG := (restrictTime (X := X) (k+1)).hasFDerivAt.comp_hasFDerivWithinAt (x,t) (hDt t)
    have hp : ∀ᶠ s : ℝ in 𝓝 t, (x,s) ∈ subSlab S :=
      Filter.Eventually.of_forall (fun s => ⟨hx,mem_univ s⟩)
    simpa [g, Function.comp_def] using (hG.comp_hasFDerivAt t ht.hasFDerivAt hp).hasDerivAt
  have hint : Continuous (fun t : ℝ => restrictTime (k+1) (D t (0,1))) :=
    (restrictTime (k+1)).continuous.comp (hD'.clm_apply continuous_const)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg t) (hint.intervalIntegrable 0 1)

#print axioms prismK_within_signed
end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC07
