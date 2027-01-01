import Reparam710AffineTime
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
theorem ambientVelocity_continuousOn_interval (α : ℝ→M) (A B : ℝ) (hab : A<B)
    (reg : ∀ t∈Icc A B,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) :
    ContinuousOn (ambientVelocity I α) (Icc A B) := by
  let J := Icc A B
  let η := fun s : ℝ=>(⟨s,1⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)
  have cη : Continuous η := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y:=(1:ℝ))))
  have ud : UniqueMDiffOn 𝓘(ℝ,ℝ) J :=
    fun s hs=>uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc hab s hs)
  have r : ContMDiffOn 𝓘(ℝ,ℝ) I 1 α J := fun s hs=>(reg s hs).contMDiffWithinAt
  have w := (r.contMDiffOn_tangentMapWithin (m:=0) (by simp) ud).continuousOn.comp cη.continuousOn
    (show MapsTo η J (TotalSpace.proj ⁻¹' J) from fun _ h=>h)
  apply w.congr
  intro s hs
  exact (tangentMapWithin_eq_tangentMap (ud s hs) ((reg s hs).mdifferentiableAt (by simp)) (p:=η s)).symm

theorem timeScaledCurve_physicalLength_eq
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (α : ℝ→M) (A B : ℝ) (hab : A<B)
    (reg : ∀ t∈Icc A B,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t) :
    (∫ t in (0:ℝ)..1,ambientSpeed I G (timeScaledCurve α A B) t) =
      ∫ t in A..B,ambientSpeed I G α t := by
  have cs : ContinuousOn (ambientSpeed I G α) (Icc A B) :=
    Real.continuous_sqrt.comp_continuousOn (cg.comp_continuousOn (ambientVelocity_continuousOn_interval I α A B hab reg))
  have sub : affineTime A B '' uIcc (0:ℝ) 1 ⊆ Icc A B := by
    rintro x ⟨t,ht,rfl⟩
    exact affineTime_mem hab.le (by simpa [uIcc_of_le zero_le_one] using ht)
  have changevar := intervalIntegral.integral_comp_mul_deriv' (a:=(0:ℝ)) (b:=1)
    (fun t _=>affineTime_hasDeriv A B t) continuousOn_const (cs.mono sub)
  calc
    (∫ t in (0:ℝ)..1,ambientSpeed I G (timeScaledCurve α A B) t) =
      ∫ t in (0:ℝ)..1,(ambientSpeed I G α ∘ affineTime A B) t * (B-A) := by
        apply intervalIntegral.integral_congr
        intro t ht
        rw [timeScaledCurve_physicalSpeed I G α A B hab.le reg t (by simpa [uIcc_of_le zero_le_one] using ht)]
        exact mul_comm _ _
    _ = ∫ t in A..B,ambientSpeed I G α t := by
      simpa [affineTime] using changevar

theorem timedSmoothReparam_sameLengthAndLeg
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (U : Set M) (α : ℝ→M) (A B : ℝ) (hab : A<B)
    (reg : ∀ t∈Icc A B,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α t)
    (inside : MapsTo α (Icc A B) U) :
    ContMDiff 𝓘(ℝ,ℝ) I 1 (smoothReparam (timeScaledCurve α A B)) ∧
    MapsTo (smoothReparam (timeScaledCurve α A B)) univ U ∧
    (∫ t in (0:ℝ)..1,ambientSpeed I G (smoothReparam (timeScaledCurve α A B)) t) =
      (∫ t in A..B,ambientSpeed I G α t) ∧
    ambientPathLength I G U (α A) (α B) (∫ t in A..B,ambientSpeed I G α t) := by
  have rg := timeScaledCurve_regular I α A B hab.le reg
  have ins : MapsTo (timeScaledCurve α A B) (Icc (0:ℝ) 1) U :=
    fun t ht=>inside (affineTime_mem hab.le ht)
  have h := smoothReparam_sameLeg I G cg U (timeScaledCurve α A B) rg ins
  have eq := (smoothReparam_physicalLength_eq I G cg (timeScaledCurve α A B) rg).trans
    (timeScaledCurve_physicalLength_eq I G cg α A B hab reg)
  refine ⟨h.1,h.2.1,eq,?_⟩
  have leg := h.2.2.2.2
  rw [timeScaledCurve_physicalLength_eq I G cg α A B hab reg] at leg
  simpa [timeScaledCurve,affineTime] using leg
#print axioms ambientVelocity_continuousOn_interval
#print axioms timeScaledCurve_physicalLength_eq
#print axioms timedSmoothReparam_sameLengthAndLeg
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
