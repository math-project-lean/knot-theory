import KnotHolonomy.ProofExecution20261113.EndHigherCovariantJets
import Mathlib.Geometry.Manifold.BumpFunction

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

namespace KnotHolonomy.ProofExecution20261113.OriginalASDSameEndConnectionPreservesItsSmoothJets

universe u

variable {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
variable (E : FramedSU2Bundle.{u} disk G)

private def sectionSmoothOn (H : ASDWeightedGauge.EndGeometry E) (σ : ASDWeightedGauge.EndSection E)
    (U : Set (ASDGeometry.Complement G)) : Prop :=
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
    (fun x => (⟨x, σ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) U

private def covariantValue (H : ASDWeightedGauge.EndGeometry E) {A : E.NativeConnection}
    (D : ASDWeightedGauge.NativeEndConnection E H A) (σ : ASDWeightedGauge.EndSection E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ q : ASDGeometry.Complement G, TangentSpace (𝓡 4) q → ASDWeightedGauge.EndFiber E q := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  exact fun q v => D.val σ q v

/-- Multiplying by a bump extends a local smooth section with its germ at the center intact. -/
private theorem exists_smooth_section_with_germ (H : ASDWeightedGauge.EndGeometry E)
    (σ : ASDWeightedGauge.EndSection E) (U : Set (ASDGeometry.Complement G)) (hU : IsOpen U)
    (hσ : sectionSmoothOn E H σ U) (q : ASDGeometry.Complement G) (hq : q ∈ U) :
    ∃ τ : ASDWeightedGauge.EndSection E, ASDWeightedGauge.SmoothEndSection E H τ ∧ ∀ᶠ x in 𝓝 q, σ x = τ x := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H.fiberBundle
  let _ := H.vectorBundle
  let _ := H.smoothBundle
  unfold sectionSmoothOn at hσ
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓡 4) q).mem_iff.mp
    (hU.mem_nhds hq)
  let τ : ASDWeightedGauge.EndSection E := fun x => χ x • σ x
  refine ⟨τ, ?_, ?_⟩
  · change ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, ASDWeightedGauge.EndModel)) ∞
      (fun x => (⟨x, τ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)))
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact χ.contMDiffAt.smul_section ((hσ x (hχ hx)).contMDiffAt (hU.mem_nhds (hχ hx)))
    · have hzero : ∀ᶠ y in 𝓝 x, χ y = 0 := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
        have hnot : y ∉ Function.support χ := fun h => hy (subset_closure h)
        simpa only [Function.mem_support, not_not] using hnot
      apply (Bundle.contMDiffAt_zeroSection (IB := 𝓡 4) (F := ASDWeightedGauge.EndModel)
        (E := ASDWeightedGauge.EndFiber E) (n := ∞) ℝ).congr_of_eventuallyEq
      filter_upwards [hzero] with y hy
      simp only [τ, hy, zero_smul, Bundle.zeroSection]
  · filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x = 1 at hx
    simp only [τ, hx, one_smul]

private theorem sectionSmoothOn_of_smooth_sections (H₀ H₁ : ASDWeightedGauge.EndGeometry E)
    (hSmooth : ∀ σ, ASDWeightedGauge.SmoothEndSection E H₀ σ → ASDWeightedGauge.SmoothEndSection E H₁ σ)
    (σ : ASDWeightedGauge.EndSection E) (U : Set (ASDGeometry.Complement G)) (hU : IsOpen U)
    (hσ : sectionSmoothOn E H₀ σ U) : sectionSmoothOn E H₁ σ U := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  let _ := H₁.fiberBundle
  let _ := H₁.vectorBundle
  let _ := H₁.smoothBundle
  unfold sectionSmoothOn
  intro q hq
  obtain ⟨τ, hτ, hEq⟩ := exists_smooth_section_with_germ E H₀ σ U hU hσ q hq
  have hNew := hSmooth τ hτ
  unfold ASDWeightedGauge.SmoothEndSection at hNew
  refine (hNew q).contMDiffWithinAt.congr_of_eventuallyEq_of_mem ?_ hq
  exact (hEq.filter_mono nhdsWithin_le_nhds).mono fun x hx =>
    congrArg (fun w : ASDWeightedGauge.EndFiber E x =>
      (⟨x, w⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) hx

/-- Agreement on globally smooth sections determines the derivative of each locally smooth germ. -/
private theorem covariantValue_eq_on_smooth_germ (H₀ H₁ : ASDWeightedGauge.EndGeometry E)
    {A : E.NativeConnection} (D₀ : ASDWeightedGauge.NativeEndConnection E H₀ A)
    (D₁ : ASDWeightedGauge.NativeEndConnection E H₁ A) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ σ, ASDWeightedGauge.SmoothEndSection E H₀ σ → ASDWeightedGauge.SmoothEndSection E H₁ σ) →
    (∀ σ, ASDWeightedGauge.SmoothEndSection E H₀ σ →
      ∀ q v, covariantValue E H₁ D₁ σ q v = covariantValue E H₀ D₀ σ q v) →
    ∀ (σ : ASDWeightedGauge.EndSection E) (U : Set (ASDGeometry.Complement G)), IsOpen U →
    sectionSmoothOn E H₀ σ U → ∀ (q : ASDGeometry.Complement G), q ∈ U →
    ∀ v : TangentSpace (𝓡 4) q, covariantValue E H₁ D₁ σ q v = covariantValue E H₀ D₀ σ q v := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hSmooth hConnection σ U hU hσ q hq v
  obtain ⟨τ, hτ, hEq⟩ := exists_smooth_section_with_germ E H₀ σ U hU hσ q hq
  have hTotal : (fun x => (⟨x, σ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E)))
      =ᶠ[𝓝 q] (fun x => (⟨x, τ x⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) :=
    hEq.mono fun x hx => congrArg (fun w : ASDWeightedGauge.EndFiber E x =>
      (⟨x, w⟩ : TotalSpace ASDWeightedGauge.EndModel (ASDWeightedGauge.EndFiber E))) hx
  have hLocality (H : ASDWeightedGauge.EndGeometry E) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (hτJ : ASDWeightedGauge.SmoothEndSection E H τ) :
      covariantValue E H D σ q v = covariantValue E H D τ q v := by
    let _ := H.fiberBundle
    let _ := H.vectorBundle
    let _ := H.smoothBundle
    unfold ASDWeightedGauge.SmoothEndSection at hτJ
    have hτAt := hτJ q
    have hσAt := hτAt.congr_of_eventuallyEq hTotal
    have h := D.val.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hσAt.mdifferentiableAt (by simp)) (hτAt.mdifferentiableAt (by simp))
      (Filter.univ_mem : (Set.univ : Set (ASDGeometry.Complement G)) ∈ 𝓝 q) hEq
    exact DFunLike.congr_fun h v
  calc
    covariantValue E H₁ D₁ σ q v = covariantValue E H₁ D₁ τ q v := hLocality H₁ D₁ (hSmooth τ hτ)
    _ = covariantValue E H₀ D₀ τ q v := hConnection τ hτ q v
    _ = covariantValue E H₀ D₀ σ q v := (hLocality H₀ D₀ hτ).symm

private def tensorSmooth (H : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ {p : ℕ}, CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p → Prop := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := H.fiberBundle
  letI := H.vectorBundle
  letI := H.smoothBundle
  intro p T
  exact CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T

private theorem tensorSmooth_of_smooth_sections (H₀ H₁ : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    (∀ σ, ASDWeightedGauge.SmoothEndSection E H₀ σ → ASDWeightedGauge.SmoothEndSection E H₁ σ) →
    ∀ {p : ℕ} (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    tensorSmooth E H₀ T → tensorSmooth E H₁ T := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro hSmooth p T hT
  apply (EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H₁ T).2
  intro U hU Y hY
  let σ : ASDWeightedGauge.EndSection E := fun x => T x (fun j => Y j x)
  change sectionSmoothOn E H₁ σ U
  exact sectionSmoothOn_of_smooth_sections E H₀ H₁ hSmooth σ U hU
    ((EndHigherCovariantJets.originalSmoothTensor_iff_local_evaluations E H₀ T).1 hT U hU Y hY)

private theorem endFirstTensor_eq_of_same_smooth_connection (H₀ H₁ : ASDWeightedGauge.EndGeometry E) :
    letI := G.ambientCharts
    letI := G.ambientManifold
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
    (D₀ : ASDWeightedGauge.NativeEndConnection E H₀ A)
    (D₁ : ASDWeightedGauge.NativeEndConnection E H₁ A),
    (∀ σ, ASDWeightedGauge.SmoothEndSection E H₀ σ → ASDWeightedGauge.SmoothEndSection E H₁ σ) →
    (∀ σ, ASDWeightedGauge.SmoothEndSection E H₀ σ →
      ∀ q v, covariantValue E H₁ D₁ σ q v = covariantValue E H₀ D₀ σ q v) →
    ∀ {p : ℕ} (T₀ T₁ : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p)
      (h₀ : tensorSmooth E H₀ T₀) (h₁ : tensorSmooth E H₁ T₁),
    T₁ = T₀ → ∀ q,
    (letI := H₁.fiberBundle; letI := H₁.vectorBundle; letI := H₁.smoothBundle;
      EndHigherCovariantJets.endFirstTensor E H₁ g D₁.val T₁ h₁ q) =
    (letI := H₀.fiberBundle; letI := H₀.vectorBundle; letI := H₀.smoothBundle;
      EndHigherCovariantJets.endFirstTensor E H₀ g D₀.val T₀ h₀ q) := by
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro g A D₀ D₁ hSmooth hConnection p T₀ T₁ h₀ h₁ hEq q
  subst T₁
  apply ContinuousMultilinearMap.ext
  intro v
  have hex (i : Fin (p + 1)) :=
    FiberBundle.exists_contMDiffOn_extend (I := 𝓡 4) (k := ∞) (Model 4) (v i)
  choose s hs hsmooth using hex
  obtain ⟨U, hUsub, hU, hq⟩ := mem_nhds_iff.mp (Filter.iInter_mem.mpr hs)
  let X (i : Fin (p + 1)) : CovariantSobolev.VectorField
      (n := 4) (M := ASDGeometry.Complement G) := FiberBundle.extend (Model 4) (v i)
  have hX : ∀ i, ContMDiffOn (𝓡 4) (𝓡 4).tangent ∞
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) U :=
    fun i => (hsmooth i).mono (fun x hx => (Set.mem_iInter.mp (hUsub hx)) i)
  have hMd (i : Fin (p + 1)) : MDifferentiableAt (𝓡 4) (𝓡 4).tangent
      (fun x => (⟨x, X i x⟩ : TangentBundle (𝓡 4) (ASDGeometry.Complement G))) q :=
    ((hX i q hq).contMDiffAt (hU.mem_nhds hq)).mdifferentiableAt (by simp)
  have hEval (H : ASDWeightedGauge.EndGeometry E) (D : ASDWeightedGauge.NativeEndConnection E H A)
      (hT : tensorSmooth E H T₀) :
      letI := H.fiberBundle
      letI := H.vectorBundle
      letI := H.smoothBundle
      covariantStep ASDWeightedGauge.EndModel g D.val p (fun Y x => T₀ x (fun j => Y j x)) X q =
        EndHigherCovariantJets.endFirstTensor E H g D.val T₀ hT q v := by
    let _ := H.fiberBundle
    let _ := H.vectorBundle
    let _ := H.smoothBundle
    simpa [X, FiberBundle.extend_apply_self] using
      EndHigherCovariantJets.covariantStep_eq_endFirstTensor E H g D.val T₀ hT q X hMd
  rw [← hEval H₁ D₁ h₁, ← hEval H₀ D₀ h₀]
  let Y (i : Fin p) := X i.succ
  let σ : ASDWeightedGauge.EndSection E := fun x => T₀ x (fun j => Y j x)
  have hσ : sectionSmoothOn E H₀ σ U :=
    EndHigherCovariantJets.tensorEvaluation_contMDiffOn E H₀ T₀ h₀ U hU Y (fun i => hX i.succ)
  change covariantValue E H₁ D₁ σ q (X 0 q) - _ =
    covariantValue E H₀ D₀ σ q (X 0 q) - _
  rw [covariantValue_eq_on_smooth_germ E H₀ H₁ D₀ D₁ hSmooth hConnection σ U hU hσ q hq (X 0 q)]

/-- The given agreement of the native connections on smooth sections transports every smooth
endomorphism-valued tensor and preserves all of its covariant jets for the fixed metric. -/
theorem the_same_native_end_connection_keeps_its_smooth_tensors_and_all_covariant_jets :
    ∀ {K : Representative} {disk : ImmersedDisk K} {G : Completion.Geometry disk}
      (E : FramedSU2Bundle.{u} disk G) (H₀ H₁ : ASDWeightedGauge.EndGeometry E),
    letI := G.ambientCharts
    letI := G.ambientManifold
    let P := ASDGeometry.Complement G
    ∀ (g : ASDGeometry.Metric G) (A : E.NativeConnection)
      (D₀ : ASDWeightedGauge.NativeEndConnection E H₀ A)
      (D₁ : ASDWeightedGauge.NativeEndConnection E H₁ A),
    let value (H : ASDWeightedGauge.EndGeometry E) (D : ASDWeightedGauge.NativeEndConnection E H A)
        (σ : ASDWeightedGauge.EndSection E) (q : P) (v : TangentSpace (𝓡 4) q) :=
      letI := H.fiberBundle
      letI := H.vectorBundle
      letI := H.smoothBundle
      D.val σ q v
    (∀ σ, ASDWeightedGauge.SmoothEndSection E H₁ σ ↔ ASDWeightedGauge.SmoothEndSection E H₀ σ) →
    (∀ σ, ASDWeightedGauge.SmoothEndSection E H₀ σ →
      ∀ q v, value H₁ D₁ σ q v = value H₀ D₀ σ q v) →
    ∀ (p : ℕ) (T : CovariantSobolev.Tensor (n := 4) (V := ASDWeightedGauge.EndFiber E) p),
    let sm (H : ASDWeightedGauge.EndGeometry E) :=
      letI := H.fiberBundle
      letI := H.vectorBundle
      letI := H.smoothBundle
      CovariantSobolev.SmoothTensor ASDWeightedGauge.EndModel T
    (sm H₀ ↔ sm H₁) ∧ ∀ (h₀ : sm H₀) (h₁ : sm H₁) (k : ℕ),
      EndHigherCovariantJets.smoothEndJetTensor E H₁ g A D₁ T h₁ k =
        EndHigherCovariantJets.smoothEndJetTensor E H₀ g A D₀ T h₀ k := by
  intro K disk G E H₀ H₁
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro P g A D₀ D₁ value hSmooth hConnection p T sm
  have hForward (σ : ASDWeightedGauge.EndSection E) := (hSmooth σ).2
  refine ⟨⟨tensorSmooth_of_smooth_sections E H₀ H₁ hForward T,
    tensorSmooth_of_smooth_sections E H₁ H₀ (fun σ => (hSmooth σ).1) T⟩, ?_⟩
  intro h₀ h₁ k
  induction k with
  | zero => rw [EndHigherCovariantJets.smoothEndJetTensor_zero,
      EndHigherCovariantJets.smoothEndJetTensor_zero]
  | succ k ih =>
    rw [EndHigherCovariantJets.smoothEndJetTensor_succ,
      EndHigherCovariantJets.smoothEndJetTensor_succ]
    funext q
    exact endFirstTensor_eq_of_same_smooth_connection E H₀ H₁ g A D₀ D₁ hForward hConnection
      _ _ (EndHigherCovariantJets.smoothEndJetTensor_smooth E H₀ g A D₀ T h₀ k)
      (EndHigherCovariantJets.smoothEndJetTensor_smooth E H₁ g A D₁ T h₁ k) ih q

#print axioms the_same_native_end_connection_keeps_its_smooth_tensors_and_all_covariant_jets

end KnotHolonomy.ProofExecution20261113.OriginalASDSameEndConnectionPreservesItsSmoothJets
