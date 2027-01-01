import Physical701HistoricalGG02CompactPhysicalDualBound
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
def ambientVelocity (α : ℝ → M) (s : ℝ) : TangentBundle I M :=
  ⟨α s,mfderiv 𝓘(ℝ,ℝ) I α s (1:ℝ)⟩
theorem ambientVelocity_continuousOn (α : ℝ → M) (reg : ∀ s∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α s) :
    ContinuousOn (ambientVelocity I α) (Icc (0:ℝ) 1) := by
  let J := Icc (0:ℝ) 1
  let η := fun s : ℝ=>(⟨s,(1:ℝ)⟩ : TangentBundle 𝓘(ℝ,ℝ) ℝ)
  have cη : Continuous η := (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).symm.continuous.comp
    (continuous_id.prodMk (continuous_const (y:=(1:ℝ))))
  have ud : UniqueMDiffOn 𝓘(ℝ,ℝ) J := fun s hs=>uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.mpr (uniqueDiffOn_Icc zero_lt_one s hs)
  have r : ContMDiffOn 𝓘(ℝ,ℝ) I 1 α J := fun s hs=>(reg s hs).contMDiffWithinAt
  have w := (r.contMDiffOn_tangentMapWithin (m:=0) (by simp) ud).continuousOn.comp cη.continuousOn
    (show MapsTo η J (TotalSpace.proj ⁻¹' J) from fun _ h=>h)
  apply w.congr; intro s hs
  exact (tangentMapWithin_eq_tangentMap (ud s hs) ((reg s hs).mdifferentiableAt (by simp)) (p:=η s)).symm

def ambientSpeed (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ) (α : ℝ → M) (s : ℝ) : ℝ :=
  let z := ambientVelocity I α s
  Real.sqrt (G z.proj z.2 z.2)

theorem actualAmbientScalarPrefix
    (G : ∀ q : M,TangentSpace I q →L[ℝ] TangentSpace I q →L[ℝ] ℝ)
    (cg : Continuous (fun z : TangentBundle I M=>G z.proj z.2 z.2))
    (F : M → ℝ) (sf : ContMDiff I 𝓘(ℝ,ℝ) 1 F) (K : ℝ) (hk : 0≤K)
    (bound : ∀ q v, (abs (α:=ℝ) (mfderiv I 𝓘(ℝ,ℝ) F q v)) ≤ K * Real.sqrt (G q v v))
    (α : ℝ → M) (reg : ∀ s∈Icc (0:ℝ) 1,ContMDiffAt 𝓘(ℝ,ℝ) I 1 α s) :
    ∀ t∈Icc (0:ℝ) 1, F (α t)-F (α 0) ≤ K*(∫ s in (0:ℝ)..1,ambientSpeed I G α s) := by
  let J := Icc (0:ℝ) 1
  let D : ℝ → ℝ := fun t=>mfderiv I 𝓘(ℝ,ℝ) F (α t) (mfderiv 𝓘(ℝ,ℝ) I α t (1:ℝ))
  have cl : Continuous (fun z : TangentBundle I M=>mfderiv I 𝓘(ℝ,ℝ) F z.proj z.2) :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ,ℝ)).continuous).comp (sf.continuous_tangentMap (by simp))
  have cv := ambientVelocity_continuousOn I α reg
  have cd : ContinuousOn D J := cl.comp_continuousOn cv
  have cs : ContinuousOn (ambientSpeed I G α) J := Real.continuous_sqrt.comp_continuousOn (cg.comp_continuousOn cv)
  have df (s : ℝ) (hs : s∈J) : HasDerivAt (F ∘ α) (D s) s := by
    have T := mfderiv_comp s ((sf _).mdifferentiableAt (by simp)) ((reg s hs).mdifferentiableAt (by simp))
    have d : DifferentiableAt ℝ (F ∘ α) s :=
      (((sf _).mdifferentiableAt (by simp)).comp s ((reg s hs).mdifferentiableAt (by simp))).differentiableAt
    convert d.hasDerivAt using 1
    rw [←fderiv_apply_one_eq_deriv]
    rw [mfderiv_eq_fderiv] at T
    exact (congrArg (fun L=>L (1:ℝ)) T).symm
  intro t ht
  have sub : Icc (0:ℝ) t ⊆ J := Icc_subset_Icc_right ht.2
  have eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=(0:ℝ)) (b:=t) (f:=F ∘ α)
    (fun s hs=>df s (sub (by simpa [uIcc_of_le ht.1] using hs))) ((cd.mono sub).intervalIntegrable_of_Icc ht.1)
  change F (α t)-F (α 0)≤_; rw [←show (∫ s in (0:ℝ)..t,D s)=F (α t)-F (α 0) from eq]
  have bd := intervalIntegral.integral_mono_on (μ:=MeasureTheory.volume) ht.1 ((cd.mono sub).intervalIntegrable_of_Icc ht.1)
    ((continuousOn_const.mul (cs.mono sub)).intervalIntegrable_of_Icc ht.1)
    (show ∀ s∈Icc (0:ℝ) t,D s ≤ K*ambientSpeed I G α s from fun s _=>(le_abs_self _).trans (bound _ _))
  have mono := intervalIntegral.integral_mono_interval (μ:=MeasureTheory.volume) (f:=ambientSpeed I G α) le_rfl ht.1 ht.2
    (Filter.Eventually.of_forall (fun s=>Real.sqrt_nonneg _)) (cs.intervalIntegrable_of_Icc zero_le_one)
  exact bd.trans (by simpa [Pi.mul_apply,intervalIntegral.integral_const_mul] using (mul_le_mul_of_nonneg_left mono hk))
#print axioms ambientVelocity_continuousOn
#print axioms actualAmbientScalarPrefix
end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG02
