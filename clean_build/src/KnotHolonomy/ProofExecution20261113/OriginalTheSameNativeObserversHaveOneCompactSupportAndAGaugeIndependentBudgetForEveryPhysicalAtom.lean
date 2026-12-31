import KnotHolonomy.ProofExecution20261113.OriginalEachActualGaugedChartPairIsOneBoundedLinearObservationOfTheFullNativeReadout
import KnotHolonomy.ProofExecution20261113.OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead
import KnotHolonomy.ProofExecution20261113.OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
open Set Filter Function MeasureTheory Manifold Bundle Module Matrix
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.FullContracts20261013
open KnotHolonomy.Dots.SharedGeometry hiding E4
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open OriginalASDDataToCoulombQuotient OriginalASDLinearizationToNativeFredholm
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open OriginalNativeCompactInteriorHolonomyEnergy hiding V
open B2853PhysicalInteriorBudget
open B2853NativeDeterminantFrame B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle BigOperators NNReal ENNReal Pointwise InnerProductSpace Matrix Matrix.Norms.Elementwise
set_option maxRecDepth 8192
set_option maxHeartbeats 4500000
set_option synthInstance.maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency false
open KnotHolonomy.Dots.Development.BoundaryTransport
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open private restrictedFrame from KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open KnotHolonomy.FullContracts20261013.CobordismPerturbations (ConnectionCore coreConnection)
open B2853ActualLoopImageCutoffs
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

open OriginalUnitBallDilationPreservesItsActualFormFiberNorms (V E4)
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (matrixRead)
open OriginalRegularSourceReadsRecoverTheActualSmoothOrdinaryFrameChange

open OriginalAChosenPhysicalLiftChangesSmoothlyToTheActualNormalizedLoopFrame
open OriginalWeakGaugeRowsHaveTheirActualConjugateCurvature (actualAd the_original_adjoint_rows_read_the_same_unitary_matrix)

open OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
open OriginalPerturbedPhysicalZeroSuppliesItsActualOrientedCurvedProjection (atCover actualOrdered)

open OriginalEachActualGaugedChartPairIsOneBoundedLinearObservationOfTheFullNativeReadout OriginalBothPhysicalChartTypesSupplyTheActualTangentsAndSmoothAtomValuesForEveryTwoFormRead
open B2853CompactTupleTransport
open private entries_from_fiber_action from
  KnotHolonomy.ProofExecution20261113.OriginalTheAlignedGaugeActionOnAnyActualPairIsABoundedLinearReadOfThePhysicalCurvature
open scoped Classical
set_option maxHeartbeats 637000000
set_option maxRecDepth 148000
set_option synthInstance.maxHeartbeats 4800000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency.types false

namespace KnotHolonomy.ProofExecution20261113.OriginalTheSameNativeObserversHaveOneCompactSupportAndAGaugeIndependentBudgetForEveryPhysicalAtom

universe u

private theorem compact_budget
    (K : Set E4) (hK : IsCompact K)
    (Q : E4 → ℝ → Prop)
    (hmono : ∀ z a b, a ≤ b → Q z a → Q z b)
    (hlocal : ∀ z ∈ K, ∃ (U : Set E4) (c : ℝ),
      IsOpen U ∧ z ∈ U ∧ ∀ x ∈ U, Q x c) :
    ∃ b : ℝ, 0 < b ∧ ∀ z ∈ K, Q z b := by
  classical
  have h : ∀ z : ↥K, ∃ (U : Set E4) (c : ℝ),
      IsOpen U ∧ z.val ∈ U ∧ ∀ x ∈ U, Q x c :=
    fun z => hlocal z.val z.property
  choose U c hh using h
  have cover : K ⊆ ⋃ z, U z := by
    intro z hz
    exact mem_iUnion.mpr ⟨⟨z,hz⟩, (hh ⟨z,hz⟩).2.1⟩
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover U (fun z => (hh z).1) cover
  let b := ∑ z ∈ t, |c z|
  have hb : 0 ≤ b := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨b + 1, add_pos_of_nonneg_of_pos hb zero_lt_one, ?_⟩
  intro z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp (ht hz)
  obtain ⟨hit, hzi⟩ := mem_iUnion.mp hi
  have hc : |c i| ≤ b :=
    Finset.single_le_sum (f := fun j => |c j|) (fun _ _ => abs_nonneg _) hit
  exact hmono z (c i) (b + 1)
    ((le_abs_self _).trans (hc.trans (le_add_of_nonneg_right zero_le_one)))
    ((hh i).2.2 z hzi)

private theorem physical_atom_majorant
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (Z : Atom S) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∃ M : ℝ, 0 ≤ M ∧
      ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
        (Y : ASDClosedGraph.TwoForm S.bundle), fixedPhysicalAtomRead S Z A Y →
      ∀ (p : OriginalNativeCompactInteriorHolonomyEnergy.P S) (v : Fin 2 → TangentSpace (𝓡 4) p),
        (p ∉ tsupport Z.ζ → Y p v = 0) ∧
        ‖Y p v‖ ≤ M * ‖Z.η p v‖ := by
  let _ := S.completion.ambientCharts
  let _ := S.completion.ambientManifold
  have hΦ : Continuous Z.Φ := by
    have hC : Continuous (fun z : Fin Z.arity → SU2 => fun i => (z i : Matrix2)) :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    simpa only [Function.comp_def, Z.stableΦ] using Z.smoothΦ.continuous.comp hC
  obtain ⟨g₀, hg₀⟩ :=
    actual_equivariant_tuple_value_has_an_attained_uniform_fiber_bound Z.Φ hΦ
  have hζ : Continuous Z.ζ := Z.smoothζ.continuous
  obtain ⟨b, hb⟩ := Z.compactζ.isCompact.exists_bound_of_continuousOn hζ.continuousOn
  have hoff (p : OriginalNativeCompactInteriorHolonomyEnergy.P S) (hp : p ∉ tsupport Z.ζ) : Z.ζ p = 0 :=
    Function.notMem_support.mp fun ht => hp (subset_closure ht)
  have hbound (p : OriginalNativeCompactInteriorHolonomyEnergy.P S) : ‖Z.ζ p‖ ≤ |b| := by
    by_cases hp : p ∈ tsupport Z.ζ
    · exact (hb p hp).trans (le_abs_self _)
    · rw [hoff p hp, norm_zero]
      exact abs_nonneg _
  refine ⟨|b| * ‖Z.Φ g₀‖, mul_nonneg (abs_nonneg _) (norm_nonneg _), ?_⟩
  intro A Y hY p v
  obtain ⟨χ, ψ, hLie, hA, _, _, _, _, he⟩ := hY
  rw [he]
  constructor
  · intro hp
    rw [actualInChartAtom_zero S _ _ _ p (hoff p hp)]
    rfl
  · simp only [localBodyAtom, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smulRight_apply, norm_smul, LinearIsometryEquiv.norm_map]
    rw [mul_right_comm |b|, mul_assoc |b|]
    exact mul_le_mul (hbound p)
      (mul_le_mul_of_nonneg_left (hg₀ _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (abs_nonneg _)

private theorem frame_recovers_fiber_norm
    {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega) (p : OriginalNativeCompactInteriorHolonomyEnergy.P S)
    (B : S.bundle.Fiber p ≃ₗᵢ[ℂ] SU2Model)
    (t : ASDAdjoint.Fiber S.bundle p) (x : V)
    (h : ∀ w, ASDAdjoint.AdjointFiber.toEnd SU2Model x (B w) =
      B (ASDAdjoint.AdjointFiber.toEnd (S.bundle.Fiber p) t w)) :
    ‖x‖ = ‖t‖ := by
  have he : AdjointUnitaryConjugation.adjointConjugation S.bundle p B t = x :=
    the_original_adjoint_rows_read_the_same_unitary_matrix.1
      (entries_from_fiber_action S p B t x h)
  rw [← he]
  exact LinearIsometryEquiv.norm_map _ _

private theorem physical_neighborhood :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    ∀ (i : I) (α : E4 → E4) (ρ : E4 → P) (X : Set E4) (y : E4),
      IsOpen X → y ∈ X → ContDiffOn ℝ ∞ α X → MapsTo α X (valid i) →
      (∀ z ∈ X, proj i (α z) = (ρ z).val) →
      (∀ z ∈ X, ∃ B, Frame i (α z) (ρ z) B) →
      ∀ (Z : Atom S) (k l : Fin 4),
      ∃ (U : Set E4) (c : ℝ), IsOpen U ∧ y ∈ U ∧ U ⊆ X ∧
        ∀ z ∈ U, ∀ (A : ASDConfiguration.SmoothSU2Connection E)
          (Y : ASDClosedGraph.TwoForm E), fixedPhysicalAtomRead S Z A Y →
          (ρ z ∉ tsupport Z.ζ → ‖read i Y (α z) k l‖ = 0) ∧
          ‖read i Y (α z) k l‖ ≤ c := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T proj obs read valid Frame i α ρ X y hX hy hα hm hp hf Z k l
  obtain ⟨Ω, v, ho, hmem, hsub, hsmooth, hpair⟩ :=
    each_actual_chart_pair_is_one_smooth_scalar_form_reading_and_uses_the_same_tangents_as_the_original_two_form
      S i α ρ X y hX hy hα hm hp
  let f := fun z => Z.η (ρ z) ![v z k, v z l]
  have hc : ContinuousOn f Ω := (hsmooth Z k l).continuousOn
  let b := ‖f y‖ + 1
  let U := Ω ∩ (fun z => ‖f z‖) ⁻¹' Iio b
  have hU : IsOpen U := hc.norm.isOpen_inter_preimage ho isOpen_Iio
  have hyU : y ∈ U := ⟨hmem, lt_add_of_pos_right ‖f y‖ (zero_lt_one : (0 : ℝ) < 1)⟩
  obtain ⟨M, hM, hbound⟩ := physical_atom_majorant S Z
  refine ⟨U, M * b, hU, hyU, fun _ hz => hsub hz.1, ?_⟩
  intro z hz A Y hY
  obtain ⟨B, hB⟩ := hf z (hsub hz.1)
  obtain ⟨γ, hγ, hread⟩ := hpair z hz.1 Y k l
  have hn : ‖read i Y (α z) k l‖ = ‖Y (ρ z) ![v z k, v z l]‖ := by
    calc
      _ = ‖obs i γ (α z)‖ := congrArg norm hread.symm
      _ = ‖γ (ρ z)‖ :=
        frame_recovers_fiber_norm S (ρ z) B (γ (ρ z)) (obs i γ (α z)) (hB γ)
      _ = _ := congrArg norm hγ
  rw [hn]
  obtain ⟨hzero, hle⟩ := hbound A Y hY (ρ z) ![v z k, v z l]
  constructor
  · intro hout
    rw [hzero hout, norm_zero]
  · have hz' : ‖f z‖ < b := hz.2
    exact hle.trans (mul_le_mul_of_nonneg_left hz'.le hM)

theorem one_family_of_actual_linear_two_form_observers_has_simultaneous_compact_budgets_and_exact_local_zero_off_each_physical_support :
  ∀ {Knot : Representative} {disk : ImmersedDisk Knot} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    let G := S.completion
    letI := G.ambientT2
    letI := G.ambientCharts
    letI := G.ambientManifold
    let E := S.bundle
    let J := S.adjoint
    letI := J.fiberBundle
    letI := J.vectorBundle
    letI := J.smoothBundle
    let P := ASDGeometry.Complement G
    letI : MeasurableSpace P := borel _
    let I := P ⊕ Completion.Surface disk
    let C := fun s => S.atlas.charts s
    let χ := fun a : P => extChartAt (𝓡 4) a
    let T := fun a : P => trivializationAt V (ASDAdjoint.Fiber E) a
    let proj := fun i : I => Sum.elim (fun (a : P) (z : Model 4) => ((χ a).symm z).val)
      (fun s => ASDGeometry.uniformizingMap G ν (C s).chart) i
    let obs := fun i : I => Sum.elim
      (fun (a : P) (v : ASDAdjoint.Section E) (z : Model 4) =>
        (T a).continuousLinearMapAt ℝ ((χ a).symm z) (v ((χ a).symm z)))
      (fun (s : Completion.Surface disk) (v : ASDAdjoint.Section E) (z : Model 4) =>
        if h : z ∈ ASDAdjoint.OffAxisSource (G := G) ν (C s).chart then
          (C s).fiberIsometry ⟨z,h⟩ (v (ASDAdjoint.coverPoint ν (C s).chart ⟨z,h⟩)) else 0) i
    let read := fun (i : I) (Y : ASDClosedGraph.TwoForm E) (z : Model 4) (k l : Fin 4) =>
      Sum.elim
        (fun a : P => (T a).continuousLinearMapAt ℝ ((χ a).symm z)
          (Y ((χ a).symm z) ![chartFrame a z k, chartFrame a z l]))
        (fun s => if hz : z ∈ atCover S s then actualOrdered S s Y ⟨z,hz⟩ k l else 0) i
    let valid := fun i : I => Sum.elim (fun a : P => (χ a).target)
      (fun s => ASDGeometry.uniformizingSource G ν (C s).chart) i
    let Frame := fun (i : I) (y : Model 4) (p : P) (A : E.Fiber p ≃ₗᵢ[ℂ] SU2Model) =>
      ∀ (γ : ASDAdjoint.Section E) (v : E.Fiber p),
        ASDAdjoint.AdjointFiber.toEnd SU2Model (obs i γ y) (A v) =
          A (ASDAdjoint.AdjointFiber.toEnd (E.Fiber p) (γ p) v)
    ∀ (i : I) (α : E4 → E4) (D : Set E4) (fallback : P),
      let q := proj i ∘ α
      IsOpen D → ContDiffOn ℝ ∞ α D → ContinuousOn q D → MapsTo α D (valid i) →
      (∀ z ∈ D, ∀ p : P, q z = p.val → ∃ B, Frame i (α z) p B) →
      ∃ (ρ : E4 → P) (J₀ : E4 → Fin 4 → Fin 4 → SU2 → ActualReadVector →L[ℝ] V),
        (∀ z ∈ D, ∀ p : P, q z = p.val → ρ z = p) ∧
        (∀ z ∈ D, ∀ (k l : Fin 4) (g : SU2) (Y : ASDClosedGraph.TwoForm E),
          J₀ z k l g (readOriginalFullCurvature S Y (ρ z)) = actualAd g (read i Y (α z) k l)) ∧
        ∀ K : Set E4, IsCompact K → K ⊆ D →
        ∀ (Z : Atom S) (k l : Fin 4),
          let support := q ⁻¹' ((fun a : P => a.val) '' tsupport Z.ζ)
          let value := fun z g (Y : ASDClosedGraph.TwoForm E) =>
            J₀ z k l g (readOriginalFullCurvature S Y (ρ z))
          IsCompact (K ∩ support) ∧
          (∀ z ∈ support, ∃ a ∈ tsupport Z.ζ, q z = a.val) ∧
          (∀ z ∈ K, z ∉ support →
            ∃ r : ℝ, 0 < r ∧ Metric.ball z r ⊆ D ∧
              ∀ x ∈ Metric.ball z r, ∀ (g : SU2) (A : ASDConfiguration.SmoothSU2Connection E)
                (Y : ASDClosedGraph.TwoForm E), fixedPhysicalAtomRead S Z A Y → value x g Y = 0) ∧
          ∃ C₀ : ℝ, 0 < C₀ ∧
            ∀ z ∈ K, ∀ (g : SU2) (A : ASDConfiguration.SmoothSU2Connection E)
              (Y : ASDClosedGraph.TwoForm E), fixedPhysicalAtomRead S Z A Y → ‖value z g Y‖ ≤ C₀ := by
  intro Knot disk ν omega S G
  let _ := G.ambientT2
  let _ := G.ambientCharts
  let _ := G.ambientManifold
  intro E J
  let _ := J.fiberBundle
  let _ := J.vectorBundle
  let _ := J.smoothBundle
  intro P
  let _ : MeasurableSpace P := borel _
  intro I C χ T proj obs read valid Frame i α D fallback q hD hα hq hm hf
  obtain ⟨ρ, J₀, hρ, hmissing, _, heval⟩ :=
    the_actual_two_form_readings_have_simultaneous_linear_observers_on_the_regular_and_the_axis_chart_even_at_the_missing_points
      S i α D fallback hm hf
  refine ⟨ρ, J₀, hρ, ?_, ?_⟩
  · exact fun z hz k l g Y => (heval z hz k l g Y).1
  intro K hK hKD Z k l support value
  let T₀ := (fun a : P => a.val) '' tsupport Z.ζ
  have hclosed : IsClosed T₀ :=
    (Z.compactζ.isCompact.image continuous_subtype_val).isClosed
  let W := D ∩ q ⁻¹' T₀ᶜ
  have hW : IsOpen W := hq.isOpen_inter_preimage hD hclosed.isOpen_compl
  have he : K ∩ support = K \ W := by
    ext z
    constructor
    · rintro ⟨hz, hs⟩
      exact ⟨hz, fun hw => hw.2 hs⟩
    · rintro ⟨hz, hw⟩
      exact ⟨hz, by
        by_contra hs
        exact hw ⟨hKD hz, hs⟩⟩
  have hcompact : IsCompact (K ∩ support) := by
    rw [he]
    exact hK.diff hW
  have hlift : ∀ z ∈ support, ∃ a ∈ tsupport Z.ζ, q z = a.val := by
    intro z hz
    obtain ⟨a, ha, haq⟩ := hz
    exact ⟨a, ha, haq.symm⟩
  let X := D ∩ q ⁻¹' (G.complementOpen : Set (Completion.Ambient disk))
  have hX : IsOpen X := hq.isOpen_inter_preimage hD G.complementOpen.isOpen
  have hxD : X ⊆ D := fun _ hz => hz.1
  have hphysical (z : E4) (hz : z ∈ X) : q z = (ρ z).val := by
    let p : P := ⟨q z, hz.2⟩
    have heq : ρ z = p := hρ z hz.1 p rfl
    rw [heq]
  have hframe (z : E4) (hz : z ∈ X) : ∃ B, Frame i (α z) (ρ z) B :=
    hf z hz.1 (ρ z) (hphysical z hz)
  have hlocal (y : E4) (hy : y ∈ X) :=
    physical_neighborhood S i α ρ X y hX hy (hα.mono hxD)
      (fun _ hz => hm (hxD hz)) hphysical hframe Z k l
  have hoff (z : E4) (hz : z ∈ W) (g : SU2)
      (A : ASDConfiguration.SmoothSU2Connection E) (Y : ASDClosedGraph.TwoForm E)
      (hY : fixedPhysicalAtomRead S Z A Y) : value z g Y = 0 := by
    by_cases h : z ∈ X
    · obtain ⟨U, c, _, hu, _, hub⟩ := hlocal z h
      have hout : ρ z ∉ tsupport Z.ζ := by
        intro hs
        exact hz.2 ⟨ρ z, hs, (hphysical z h).symm⟩
      apply norm_eq_zero.mp
      exact (heval z hz.1 k l g Y).2.trans ((hub z hu A Y hY).1 hout)
    · have hnone : ¬ ∃ p : P, q z = p.val := by
        rintro ⟨p, hp⟩
        apply h
        refine ⟨hz.1, ?_⟩
        change q z ∈ (G.complementOpen : Set (Completion.Ambient disk))
        rw [hp]
        exact p.property
      have hzero := (hmissing z hz.1 hnone).2 k l g
      change J₀ z k l g (readOriginalFullCurvature S Y (ρ z)) = 0
      simp only [hzero, _root_.zero_apply]
  refine ⟨hcompact, hlift, ?_, ?_⟩
  · intro z hz hs
    have hw : z ∈ W := ⟨hKD hz, hs⟩
    obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.mp hW z hw
    exact ⟨r, hr, fun _ hx => (hrW hx).1, fun x hx => hoff x (hrW hx)⟩
  · let Q := fun z c => ∀ (g : SU2) (A : ASDConfiguration.SmoothSU2Connection E)
        (Y : ASDClosedGraph.TwoForm E), fixedPhysicalAtomRead S Z A Y → ‖value z g Y‖ ≤ c
    refine compact_budget K hK Q ?_ ?_
    · intro z a b hab ha g A Y hY
      exact (ha g A Y hY).trans hab
    · intro z hz
      by_cases hs : z ∈ support
      · obtain ⟨p, _, hp⟩ := hlift z hs
        have hx : z ∈ X := by
          refine ⟨hKD hz, ?_⟩
          change q z ∈ (G.complementOpen : Set (Completion.Ambient disk))
          rw [hp]
          exact p.property
        obtain ⟨U, c, ho, hu, hsub, hub⟩ := hlocal z hx
        refine ⟨U, c, ho, hu, ?_⟩
        intro x hxU g A Y hY
        exact (heval x (hxD (hsub hxU)) k l g Y).2.trans_le (hub x hxU A Y hY).2
      · refine ⟨W, 0, hW, ⟨hKD hz, hs⟩, ?_⟩
        intro x hx g A Y hY
        rw [hoff x hx g A Y hY, norm_zero]

end KnotHolonomy.ProofExecution20261113.OriginalTheSameNativeObserversHaveOneCompactSupportAndAGaugeIndependentBudgetForEveryPhysicalAtom
