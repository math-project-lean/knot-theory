import KnotHolonomy.ProofExecution20261113.OriginalASDSameEndConnectionPreservesItsSmoothJets
import KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction

noncomputable section

open Set Function Filter Bundle Manifold
open scoped Topology ContDiff Manifold BigOperators
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.FullContracts20261013.CovariantSobolev
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Dots.Development.GaugeGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDCommonSmoothEndTensorHasItsSameNativeJets

universe u

open private sectionSmoothOn covariantValue tensorSmooth from
  KnotHolonomy.ProofExecution20261113.OriginalASDSameEndConnectionPreservesItsSmoothJets
open private smoothOriginalSection_surjective_at from
  KnotHolonomy.ProofExecution20261113.NativeEndConnectionConstruction

variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
variable (E : FramedSU2Bundle.{u} d G)

/-- One cutoff globalizes the same local germ in both actual bundle geometries. -/
private theorem exists_common_smooth_section_with_germ (H₀ H₁ : ASDWeightedGauge.EndGeometry E)
    (σ : ASDWeightedGauge.EndSection E) (U : Set (ASDGeometry.Complement G)) (hU : IsOpen U)
    (hσ₀ : sectionSmoothOn E H₀ σ U) (hσ₁ : sectionSmoothOn E H₁ σ U)
    (q : ASDGeometry.Complement G) (hq : q ∈ U) :
    ∃ τ : ASDWeightedGauge.EndSection E,
      ASDWeightedGauge.SmoothEndSection E H₀ τ ∧ ASDWeightedGauge.SmoothEndSection E H₁ τ ∧
        ∀ᶠ x in 𝓝 q, σ x = τ x := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
    (hU.mem_nhds hq)
  let τ : ASDWeightedGauge.EndSection E := fun x => χ x • σ x
  have hSmooth (H : ASDWeightedGauge.EndGeometry E) (hσ : sectionSmoothOn E H σ U) :
      ASDWeightedGauge.SmoothEndSection E H τ := by
    let _ := H.fiberBundle
    let _ := H.vectorBundle
    let _ := H.smoothBundle
    unfold sectionSmoothOn at hσ
    change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)))
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact χ.contMDiffAt.smul_section ((hσ x (hχ hx)).contMDiffAt (hU.mem_nhds (hχ hx)))
    · have hZero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have hNot : y ∉ Function.support χ := fun h => hy (subset_closure h)
        simpa only [Function.mem_support, not_not] using hNot
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDWeightedGauge.EndModel)
        (E := ASDWeightedGauge.EndFiber E) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hZero] with y hy
      simp only [τ, hy, zero_smul, Bundle.zeroSection]
  refine ⟨τ, hSmooth H₀ hσ₀, hSmooth H₁ hσ₁, ?_⟩
  filter_upwards [χ.eventuallyEq_one] with x hx
  change χ x = 1 at hx
  simp only [τ, hx, one_smul]

/-- The same reference acts on both cutoffs by the same commutator on original test sections. -/
private theorem covariantValue_eq_on_common_smooth_germ (H₀ H₁ : ASDWeightedGauge.EndGeometry E)
    {A : E.NativeConnection} (D₀ : ASDWeightedGauge.NativeEndConnection E H₀ A)
    (D₁ : ASDWeightedGauge.NativeEndConnection E H₁ A) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (σ : ASDWeightedGauge.EndSection E) (U : Set (ASDGeometry.Complement G)), IsOpen U →
      sectionSmoothOn E H₀ σ U → sectionSmoothOn E H₁ σ U →
      ∀ (q : ASDGeometry.Complement G), q ∈ U →
      ∀ v : TangentSpace (𝓡 4) q, covariantValue E H₁ D₁ σ q v = covariantValue E H₀ D₀ σ q v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro σ U hU hσ₀ hσ₁ q hq v
  obtain ⟨τ, hτ₀, hτ₁, hEq⟩ := exists_common_smooth_section_with_germ E H₀ H₁ σ U hU hσ₀ hσ₁ q hq
  have hTotal : (fun x => (⟨x, σ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)))
      =ᶠ[𝓝 q] (fun x => (⟨x, τ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) :=
    hEq.mono fun x hx => congrArg (fun w : ASDWeightedGauge.EndFiber E x =>
      (⟨x, w⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) hx
  have hLocality (H : ASDWeightedGauge.EndGeometry E) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (hτ : ASDWeightedGauge.SmoothEndSection E H τ) :
      covariantValue E H D σ q v = covariantValue E H D τ q v := by
    let _ := H.fiberBundle
    let _ := H.vectorBundle
    let _ := H.smoothBundle
    unfold ASDWeightedGauge.SmoothEndSection at hτ
    have hτAt := hτ q
    have hσAt := hτAt.congr_of_eventuallyEq hTotal
    have h := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hσAt.mdifferentiableAt (by simp)) (hτAt.mdifferentiableAt (by simp))
      (Filter.univ_mem : (Set.univ : Set (ASDGeometry.Complement G)) ∈ 𝓝 q) hEq
    exact DFunLike.congr_fun h v
  have hCommon : covariantValue E H₁ D₁ τ q v = covariantValue E H₀ D₀ τ q v := by
    change ASDAdjoint.FrobeniusEnd.toEnd _ (covariantValue E H₁ D₁ τ q v) =
      ASDAdjoint.FrobeniusEnd.toEnd _ (covariantValue E H₀ D₀ τ q v)
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨s, hs, hw⟩ := smoothOriginalSection_surjective_at E q w
    rw [← hw]
    exact (D₁.property.2 τ s hτ₁ hs q v).trans (D₀.property.2 τ s hτ₀ hs q v).symm
  calc
    covariantValue E H₁ D₁ σ q v = covariantValue E H₁ D₁ τ q v := hLocality H₁ D₁ hτ₁
    _ = covariantValue E H₀ D₀ τ q v := hCommon
    _ = covariantValue E H₀ D₀ σ q v := (hLocality H₀ D₀ hτ₀).symm

private theorem endFirstTensor_eq_on_common_smooth_tensor (H₀ H₁ : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D₀ : ASDWeightedGauge.NativeEndConnection E H₀ A)
      (D₁ : ASDWeightedGauge.NativeEndConnection E H₁ A)
      {p : ℕ} (T₀ T₁ : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (h₀ : tensorSmooth E H₀ T₀) (h₁ : tensorSmooth E H₁ T₁),
    T₁ = T₀ → ∀ q,
    (letI := H₁.fiberBundle; letI := H₁.vectorBundle; letI := H₁.smoothBundle;
      EndHigherCovariantJets.endFirstTensor E H₁ g D₁.val T₁ h₁ q) =
    (letI := H₀.fiberBundle; letI := H₀.vectorBundle; letI := H₀.smoothBundle;
      EndHigherCovariantJets.endFirstTensor E H₀ g D₀.val T₀ h₀ q) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g A D₀ D₁ p T₀ T₁ h₀ h₁ hEq q
  subst T₁
  apply ContinuousMultilinearMap.ext
  intro v
  let X (i : Fin (p + 1)) : CovariantSobolev.VectorField
      (n := 4) (M := ASDGeometry.Complement G) := FiberBundle.extend (Model 4) (v i)
  let Y (i : Fin p) := X i.succ
  have hex (i : Fin p) :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 4) (k := ∞) (Model 4) (v i.succ)
  choose s hs hsmooth using hex
  obtain ⟨U, hUsub, hU, hq⟩ := mem_nhds_iff.mp (Filter.iInter_mem.mpr hs)
  have hY : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, Y i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U :=
    fun i => (hsmooth i).mono (fun x hx => (Set.mem_iInter.mp (hUsub hx)) i)
  have hValue (H : ASDWeightedGauge.EndGeometry E) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (hT : tensorSmooth E H T₀) :
      letI := H.fiberBundle
      letI := H.vectorBundle
      letI := H.smoothBundle
      EndHigherCovariantJets.endFirstTensor E H g D.val T₀ hT q v =
        covariantStep ASDWeightedGauge.EndModel g D.val p (fun Z x => T₀ x (fun j => Z j x)) X q := by
    let _ := H.fiberBundle
    let _ := H.vectorBundle
    let _ := H.smoothBundle
    exact congrFun (EndHigherCovariantJets.endFirstTensor_full_value E H g D.val T₀ hT q) v
  rw [hValue H₁ D₁ h₁, hValue H₀ D₀ h₀]
  let σ : ASDWeightedGauge.EndSection E := fun x => T₀ x (fun j => Y j x)
  have hσ (H : ASDWeightedGauge.EndGeometry E) (hT : tensorSmooth E H T₀) :
      sectionSmoothOn E H σ U :=
    EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H T₀ hT U hU Y hY
  change covariantValue E H₁ D₁ σ q (X 0 q) - _ =
    covariantValue E H₀ D₀ σ q (X 0 q) - _
  rw [covariantValue_eq_on_common_smooth_germ E H₀ H₁ D₀ D₁ σ U hU
    (hσ H₀ h₀) (hσ H₁ h₁) q hq (X 0 q)]

/-- A physical endomorphism-valued tensor smooth in both geometries has the same
covariant jets for the two native realizations of the given reference. -/
theorem the_same_common_smooth_end_tensor_has_all_its_same_native_covariant_jets :

    ∀ {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
      (E : FramedSU2Bundle.{u} d G) (H₀ H₁ : ASDWeightedGauge.EndGeometry E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D₀ : ASDWeightedGauge.NativeEndConnection E H₀ A)
      (D₁ : ASDWeightedGauge.NativeEndConnection E H₁ A)
      {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    let sm (H : ASDWeightedGauge.EndGeometry E) :=
      letI := H.fiberBundle
      letI := H.vectorBundle
      letI := H.smoothBundle
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T
    ∀ (h₀ : sm H₀) (h₁ : sm H₁) (k : ℕ),
      EndHigherCovariantJets.smoothEndJetTensor E H₁ g A D₁ T h₁ k =
        EndHigherCovariantJets.smoothEndJetTensor E H₀ g A D₀ T h₀ k := by
  intro K d G E H₀ H₁
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g A D₀ D₁ p T sm h₀ h₁ k
  induction k with
  | zero => rw [EndHigherCovariantJets.smoothEndJetTensor_zero,
      EndHigherCovariantJets.smoothEndJetTensor_zero]
  | succ k ih =>
    rw [EndHigherCovariantJets.smoothEndJetTensor_succ,
      EndHigherCovariantJets.smoothEndJetTensor_succ]
    funext q
    exact endFirstTensor_eq_on_common_smooth_tensor E H₀ H₁ g A D₀ D₁
      _ _ (EndHigherCovariantJets.smoothEndJetTensor_smooth E H₀ g A D₀ T h₀ k)
      (EndHigherCovariantJets.smoothEndJetTensor_smooth E H₁ g A D₁ T h₁ k) ih q

#print axioms the_same_common_smooth_end_tensor_has_all_its_same_native_covariant_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDCommonSmoothEndTensorHasItsSameNativeJets

