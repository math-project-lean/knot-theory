import Lean
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport

noncomputable section
open Set Filter Function MeasureTheory
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ProofExecution20261113 PhysicalTangentMetric PhysicalTangent
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open KnotHolonomy.ProofExecution20261113.OriginalASDSelectedSourceUsesItsActualFrames
open scoped _root_.Topology NNReal ENNReal BigOperators
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false
set_option maxRecDepth 4096
set_option maxHeartbeats 6500000

namespace KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom
open Bundle Manifold
open scoped Manifold Bundle

universe u
open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
open private positiveMetricBasis double_pair_sum from
  KnotHolonomy.ProofExecution20261113.OriginalASDWeakCurvatureHasItsNativeFiniteEnergyAndKappa
open private actual_hodge_at_smul from
  KnotHolonomy.ProofExecution20261113.OriginalASDSourceAndSelfDualTargetHaveTheirExactClosedCarriers

variable {K : Representative} {d : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

-- Append in B2853ActualPhysicalSelfDualAtom before the module end.
open KnotHolonomy.Dots.Development.SingularAnalysis.SU2HilbertTrace

/-- The known original unit generator is used only as a geometric norm
majorant in one native frame. It is not a replacement perturbation. -/
def actualUnitAdjointModel : ASDAdjoint.AdjointModel :=
  AdjointModelIdentification.modelIdentification.val.symm (diagonal 1)

theorem actualUnitAdjointModel_norm : ‖actualUnitAdjointModel‖ = 1 := by
  rw [actualUnitAdjointModel, LinearIsometryEquiv.norm_map, norm_diagonal]
  norm_num

theorem actualInnerAtom_pointwise_majorized_by_same_scalar_form
    (S : ASDSetup.Raw.{u} d ν omega) (ζ : Base S → ℝ) (η : ASDGeometry.TwoForm S.completion)
    (j j₀ : ASDAdjoint.Section S.bundle) (M : ℝ) (hM : 0 ≤ M) :
    letI : ∀ q : Base S, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
    letI : ∀ q : Base S, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
    letI : ∀ q : Base S, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    (∀ q, ‖j q‖ ≤ M) → (∀ q, ‖j₀ q‖ = 1) →
    ∀ q, ‖readOriginalFullCurvature S (localBodyAtom S ζ η j) q‖ ≤
      M * ‖readOriginalFullCurvature S (localBodyAtom S ζ η j₀) q‖ := by
  letI : ∀ q : Base S, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : Base S, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : Base S, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro hJ hJ₀ q
  let L := ‖readOriginalFullCurvature S (localBodyAtom S ζ η j) q‖
  let R := ‖readOriginalFullCurvature S (localBodyAtom S ζ η j₀) q‖
  have ha := the_actual_native_atom_has_the_same_exact_half_square_in_its_physical_read S ζ η j q
  have hb := the_actual_native_atom_has_the_same_exact_half_square_in_its_physical_read S ζ η j₀ q
  dsimp only at ha hb
  rw [hJ₀ q,one_pow,mul_one] at hb
  have hEq : L^2 = R^2 * ‖j q‖^2 := by
    change L^2 / 2 = _ at ha
    change R^2 / 2 = _ at hb
    rw [← hb] at ha
    linarith
  have hPow : ‖j q‖^2 ≤ M^2 := (sq_le_sq₀ (norm_nonneg _) hM).2 (hJ q)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).1
  change L^2 ≤ (M * R)^2
  rw [hEq,mul_pow,mul_comm (M^2)]
  exact mul_le_mul_of_nonneg_left hPow (sq_nonneg R)

/-- Linear bound on the original Hilbert representative, with the same
physical volume measure as the end loads. The exposed native energy norm
is this exact norm divided by √2, not an arbitrary tensor norm. -/
theorem actualInnerAtom_native_L2_norm_bounded_by_fixed_geometric_majorant
    (S : ASDSetup.Raw.{u} d ν omega) (ζ : Base S → ℝ) (η : ASDGeometry.TwoForm S.completion)
    (j j₀ : ASDAdjoint.Section S.bundle) (M : ℝ) (hM : 0 ≤ M) :
    letI : MeasurableSpace (Base S) := borel _
    letI : ∀ q : Base S, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
    letI : ∀ q : Base S, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
    letI : ∀ q : Base S, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
      fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
    (∀ q, ‖j q‖ ≤ M) → (∀ q, ‖j₀ q‖ = 1) →
    let f := readOriginalFullCurvature S (localBodyAtom S ζ η j)
    let f₀ := readOriginalFullCurvature S (localBodyAtom S ζ η j₀)
    ∀ (h : MemLp f 2 S.measure) (h₀ : MemLp f₀ 2 S.measure),
      ‖h.toLp f‖ ≤ M * ‖h₀.toLp f₀‖ := by
  letI : MeasurableSpace (Base S) := borel _
  letI : ∀ q : Base S, NormedAddCommGroup (S.bundle.Fiber q) := FramedSU2Bundle.normedFiber S.bundle
  letI : ∀ q : Base S, InnerProductSpace ℂ (S.bundle.Fiber q) := FramedSU2Bundle.hermitianFiber S.bundle
  letI : ∀ q : Base S, NormedAddCommGroup (ASDAdjoint.Fiber S.bundle q) :=
    fun q => inferInstanceAs (NormedAddCommGroup (ASDAdjoint.AdjointFiber (S.bundle.Fiber q)))
  intro hJ hJ₀ f f₀ h h₀
  have hA := actualInnerAtom_pointwise_majorized_by_same_scalar_form S ζ η j j₀ M hM hJ hJ₀
  have hB : ∀ᵐ q ∂S.measure, ‖f q‖ ≤ M * ‖f₀ q‖ := ae_of_all _ hA
  let g : Base S → ℝ := M • (fun q => ‖f₀ q‖)
  have hg : ∀ᵐ q ∂S.measure, ‖f q‖ ≤ g q := by
    simpa only [g, Pi.smul_apply, smul_eq_mul] using hB
  have hLp : eLpNorm f 2 S.measure ≤ ENNReal.ofReal M * eLpNorm f₀ 2 S.measure := calc
    eLpNorm f 2 S.measure ≤ eLpNorm g 2 S.measure :=
      eLpNorm_mono_ae_real (p := (2 : ℝ≥0∞)) h.aestronglyMeasurable hg
    _ = _ := by
      change eLpNorm (M • (fun q => ‖f₀ q‖)) 2 S.measure = _
      rw [eLpNorm_const_smul, eLpNorm_norm _ h₀.aestronglyMeasurable,
        Real.enorm_eq_ofReal_abs, abs_of_nonneg hM]
  rw [Lp.norm_toLp,Lp.norm_toLp]
  have hfinite : ENNReal.ofReal M * eLpNorm f₀ 2 S.measure ≠ ⊤ :=
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h₀.eLpNorm_lt_top).ne
  exact (ENNReal.toReal_mono hfinite hLp).trans
    (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM])


end KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom

/- Assemble on the same original S; this is a checked-shape *source draft*
for the actual compact interior smoothing data, not a formal verification. -/
namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

open Set Filter Bundle Manifold MeasureTheory Function
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.GaugeGeometry KnotHolonomy.Dots.Development.ManifoldConnections
open KnotHolonomy.Dots.Development.BoundaryTransport
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.B2853NativeMovingLoops
open KnotHolonomy.ProofExecution20261113.B2853ActualLoopImageCutoffs
open KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open KnotHolonomy.ProofExecution20261113.B2853CompactTupleTransport
open KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open scoped _root_.Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction

universe u
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

abbrev P (S : ASDSetup.Raw.{u} disk ν omega) := ASDGeometry.Complement S.completion
abbrev V := ASDAdjoint.AdjointModel
abbrev Z := Model 4

/-- The actual source of each atom from the interior v2 recipe. Imposing a
smooth ambient presentation of the equivariant finite-dimensional test is
a property of this particular table, not an asserted Whitney extension of
arbitrary tests; charged smooth atoms are permitted. No Ω estimate, Ω
regularity, gauge equality or zero of the modified equation is an input. -/
structure Atom (S : ASDSetup.Raw.{u} disk ν omega) where
  arity : ℕ
  baseChart : P S
  frameChart : P S
  ζ : P S → ℝ
  η : ASDGeometry.TwoForm S.completion
  Φ : (Fin arity → SU2) → V
  Φambient : (Fin arity → Matrix2) → V
  parameterOpen : Set Z
  parameterTimeOpen : Set (Z × ℝ)
  Q : Fin arity → (Z × ℝ) → P S
  parameter_isOpen : IsOpen parameterOpen
  time_isOpen : IsOpen parameterTimeOpen
  time_covers_core : parameterOpen ×ˢ Icc (0 : ℝ) 1 ⊆ parameterTimeOpen
  stableΦ : ∀ z, Φambient (fun i => (z i : Matrix2)) = Φ z
  smoothΦ : ContDiff ℝ ∞ Φambient
  equivariantΦ : ∀ (g : SU2) (z : Fin arity → SU2),
    ASDAdjoint.modelMatrix (Φ (fun i => g * z i * g⁻¹)) =
      (g : Matrix2) * ASDAdjoint.modelMatrix (Φ z) * (g⁻¹ : SU2)
  compactζ : HasCompactSupport ζ
  smoothζ :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ζ
  selfDualη :
    letI := S.completion.ambientCharts
    ∀ q, ASDGeometry.hodgeAt S.completion S.metricData.metric q (η q) = η q
  smoothη :
    letI := S.completion.ambientCharts
    ∀ (a : P S) (index : Fin 2 → Fin 4),
      let c := extChartAt (𝓡 4) a
      ContDiffOn ℝ ∞ (fun z : Z =>
        η (c.symm z) (fun j => chartFrame a z (index j))) c.target
  support_reads :
    letI := S.completion.ambientCharts
    let c := extChartAt (𝓡 4) baseChart
    ∀ q ∈ tsupport ζ, q ∈ c.source ∧ c q ∈ parameterOpen
  smoothQ :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ i, ContMDiffOn 𝓘(ℝ,Z × ℝ) (𝓡 4) ∞ (Q i) parameterTimeOpen
  smoothSlices :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ i x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q i (x,t))
  commonBase :
    letI := S.completion.ambientCharts
    let c := extChartAt (𝓡 4) baseChart
    ∀ q ∈ tsupport ζ, ∀ i, Q i (c q,0) = q ∧ Q i (c q,1) = q
  actualLoopImage_in_normalizing_chart :
    letI := S.completion.ambientCharts
    let c := extChartAt (𝓡 4) baseChart
    ∀ q ∈ tsupport ζ, ∀ i t, t ∈ Icc (0 : ℝ) 1 →
      Q i (c q,t) ∈ complementFrameDomain S.bundle frameChart
  actualOutput_in_normalizing_chart :
    tsupport ζ ⊆ complementFrameDomain S.bundle frameChart

def originalWholeLoopImage (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) :
    Set (P S) := by
  letI := S.completion.ambientCharts
  let c := extChartAt (𝓡 4) X.baseChart
  exact (⋃ i : Fin X.arity,
    (fun p : P S × ℝ => X.Q i (c p.1,p.2)) '' (tsupport X.ζ ×ˢ Icc (0 : ℝ) 1))

private theorem originalWholeLoopImage_isCompact
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) :
    IsCompact (originalWholeLoopImage S X) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let c := extChartAt (𝓡 4) X.baseChart
  apply isCompact_iUnion
  intro i
  have hCC : ContinuousOn c (tsupport X.ζ) :=
    (continuousOn_extChartAt _).mono (fun q hq => (X.support_reads q hq).1)
  let C := tsupport X.ζ ×ˢ Icc (0 : ℝ) 1
  have hp : ContinuousOn (fun p : P S × ℝ => (c p.1,p.2)) C :=
    (hCC.comp continuous_fst.continuousOn (fun p hp => hp.1)).prodMk continuous_snd.continuousOn
  refine (X.compactζ.isCompact.prod isCompact_Icc).image_of_continuousOn ?_
  apply (X.smoothQ i).continuousOn.comp hp
  intro p hp
  exact X.time_covers_core ⟨(X.support_reads p.1 hp.1).2,hp.2⟩

private theorem originalWholeLoopImage_inside_frame
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) :
    originalWholeLoopImage S X ⊆ complementFrameDomain S.bundle X.frameChart := by
  letI := S.completion.ambientCharts
  intro x hx
  obtain ⟨i,p,hp,rfl⟩ := mem_iUnion.mp hx
  exact X.actualLoopImage_in_normalizing_chart p.1 hp.1 i p.2 hp.2


/-- This is smoothness in the exact CovariantSobolev/S chart coefficient
definition, not the assertion of smoothness of the output as an added premise. -/
theorem sameNativeBodyAtom_smooth_from_actual_local_scalar_and_adjoint
    (S : ASDSetup.Raw.{u} disk ν omega) (X : Atom S) (j : ASDAdjoint.Section S.bundle) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI := S.adjoint.fiberBundle
    letI := S.adjoint.vectorBundle
    letI := S.adjoint.smoothBundle
    (∀ q ∈ tsupport X.ζ, ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,V)) ∞
      (fun x => (⟨x,j x⟩ : TotalSpace V (ASDAdjoint.Fiber S.bundle))) q) →
    CovariantSobolev.SmoothTensor V (fun q => (localBodyAtom S X.ζ X.η j q).toContinuousMultilinearMap) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  intro hj a ix
  let c := extChartAt (𝓡 4) a
  let e := trivializationAt V (ASDAdjoint.Fiber S.bundle) a
  let U : Set Z := c.target ∩ c.symm ⁻¹' e.baseSet
  let s (z : Z) := X.ζ (c.symm z) * X.η (c.symm z) (fun k => chartFrame a z (ix k))
  let T := localBodyAtom S X.ζ X.η j
  let row (z : Z) := (e ⟨c.symm z,T (c.symm z) (fun k => chartFrame a z (ix k))⟩).2
  change ContDiffOn ℝ ∞ row U
  intro z hz
  apply ContDiffAt.contDiffWithinAt
  let q := c.symm z
  have hΦ : ContMDiffAt 𝓘(ℝ,Z) (𝓡 4) ∞ (c.symm : Z → P S) z :=
    (contMDiffOn_extChartAt_symm (I := 𝓡 4) (n := ∞) a z hz.1).contMDiffAt
      ((isOpen_extChartAt_target a).mem_nhds hz.1)
  have hU : IsOpen U :=
    (continuousOn_extChartAt_symm (I := 𝓡 4) a).isOpen_inter_preimage
      (isOpen_extChartAt_target a) e.open_baseSet
  have hEq (w : Z) (hw : w ∈ U) :
      row w = s w • (e (⟨c.symm w,j (c.symm w)⟩ : TotalSpace V (ASDAdjoint.Fiber S.bundle))).2 := by
    change (e ⟨c.symm w,T (c.symm w) (fun k => chartFrame a w (ix k))⟩).2 = _
    rw [← e.continuousLinearMapAt_apply_of_mem ℝ hw.2,
      ← e.continuousLinearMapAt_apply_of_mem ℝ hw.2]
    simp only [T,localBodyAtom,s,ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.smulRight_apply,map_smul,smul_smul]
  by_cases hq : q ∈ tsupport X.ζ
  · have hj' := (hj q hq).comp z hΦ
    let zT : TotalSpace V (ASDAdjoint.Fiber S.bundle) := ⟨q,j q⟩
    have hE : ContMDiffAt ((𝓡 4).prod 𝓘(ℝ,V)) ((𝓡 4).prod 𝓘(ℝ,V)) ∞ e zT :=
      (e.contMDiffOn (IB := 𝓡 4) (n := ∞)).contMDiffAt
        (e.open_source.mem_nhds (e.mem_source.mpr hz.2))
    have hJRead := ((hE.comp z hj').snd).contDiffAt
    have hScalar : ContDiffAt ℝ ∞ s z :=
      ((X.smoothζ.contMDiffAt.comp z hΦ).contDiffAt).mul
        ((X.smoothη a ix z hz.1).contDiffAt ((isOpen_extChartAt_target a).mem_nhds hz.1))
    apply (hScalar.smul hJRead).congr_of_eventuallyEq
    filter_upwards [hU.mem_nhds hz] with w hw
    exact hEq w hw
  · have h0 : ∀ᶠ w in 𝓝 z, c.symm w ∉ tsupport X.ζ :=
      hΦ.continuousAt.eventually (isClosed_closure.isOpen_compl.mem_nhds hq)
    apply (contDiffAt_const (c := (0 : V))).congr_of_eventuallyEq
    filter_upwards [h0,hU.mem_nhds hz] with w hw hwu
    have hZ : X.ζ (c.symm w) = 0 :=
      Function.notMem_support.mp fun hm => hw (subset_closure hm)
    simp [hEq w hwu,s,hZ]

/-- An atom value is genuinely attached to this A and these loop/η/cutoff
data. Its unit-profile read is only used to compute a uniform bound. -/
theorem the_same_actual_compact_interior_holonomy_atom_has_its_original_native_energy
    (S : ASDSetup.Raw.{u} disk ν omega) (hG : S.GeometryConditions)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S)
    (X : Atom S) (A : ASDConfiguration.SmoothSU2Connection S.bundle) :
    let G := S.completion
    letI := G.ambientCharts
    letI := G.ambientManifold
    letI : MeasurableSpace (P S) := borel _
    ∃ (χ ψ : P S → ℝ)
      (hLie : ∀ q v, plateauMatrix S.bundle X.frameChart χ ψ A q v ∈ su2)
      (hA : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
        (fun z : TangentBundle (𝓡 4) (P S) =>
          plateauMatrix S.bundle X.frameChart χ ψ A z.proj z.snd)),
      (∀ j, ASDConfiguration.SmoothSection S.bundle (cutColumn S.bundle X.frameChart χ j)) ∧
      tsupport χ ⊆ complementFrameDomain S.bundle X.frameChart ∧
      (∀ q ∈ originalWholeLoopImage S X, χ =ᶠ[𝓝 q] (fun _ => 1)) ∧
      (∀ q ∈ originalWholeLoopImage S X, ψ q = 1) ∧
      let c := extChartAt (𝓡 4) X.baseChart
      let H := fun (q : P S) i => curveHolonomy (𝓡 4) (plateauMatrix S.bundle X.frameChart χ ψ A)
        hLie hA (fun t => X.Q i (c q,t)) (X.smoothSlices i (c q))
      let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
      let Ω := localBodyAtom S X.ζ X.η (fun q => (U q).symm (X.Φ (H q)))
      let Ω₁ := localBodyAtom S X.ζ X.η (fun q => (U q).symm actualUnitAdjointModel)
      let f := readOriginalFullCurvature S Ω
      let f₁ := readOriginalFullCurvature S Ω₁
      ∃ g₀ : Fin X.arity → SU2, (∀ g, ‖X.Φ g‖ ≤ ‖X.Φ g₀‖) ∧
        (∀ q ∉ tsupport X.ζ, Ω q = 0) ∧
        ASDClosedGraph.selfDualPart S.bundle S.metricData.metric Ω = Ω ∧
        ∃ (h : MemLp f 2 S.measure) (h₁ : MemLp f₁ 2 S.measure),
          let B := ‖X.Φ g₀‖ * ‖h₁.toLp f₁‖ / Real.sqrt 2
          0 ≤ B ∧ ‖h.toLp f‖^2 / (2 : ℝ) ≤ B^2 := by
  classical
  intro G
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI : MeasurableSpace (P S) := borel _
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let L := originalWholeLoopImage S X
  obtain ⟨χ,ψ,_hχK,_hψK,hχ,hψ,hχU,hψU,hOne⟩ :=
    the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs G L
      (complementFrameDomain S.bundle X.frameChart) (originalWholeLoopImage_isCompact S X)
      (complementFrameDomain_open S.bundle _) (originalWholeLoopImage_inside_frame S X)
  have hCols := original_normalized_cut_column_smooth S.bundle X.frameChart χ hχ hχU
  obtain ⟨hLie,hSmooth,hRead⟩ :=
    the_actual_native_su2_curve_coefficient_has_a_smooth_cutoff_extension
      S.bundle X.frameChart χ ψ A hCols hψ hψU
  have hGerm (q : P S) (hq : q ∈ L) : χ =ᶠ[𝓝 q] (fun _ => 1) := by
    have hqPlateau := hOne q hq
    have hPos : q ∈ tsupport ψ := subset_closure (by simp [Function.mem_support,hqPlateau])
    filter_upwards [isOpen_interior.mem_nhds (hψU hPos).2] with p hp
    have hp' : p ∈ {y : P S | χ y = 1} := interior_subset hp
    exact hp'
  refine ⟨χ,ψ,hLie,hSmooth,hCols,hχU,hGerm,hOne,?_⟩
  let c := extChartAt (𝓡 4) X.baseChart
  let V₀ := plateauMatrix S.bundle X.frameChart χ ψ A
  let H₀ (x : Z) (i : Fin X.arity) :=
    curveHolonomy (𝓡 4) V₀ hLie hSmooth (fun t => X.Q i (x,t)) (X.smoothSlices i x)
  let adjRead := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
  let j (q : P S) := (adjRead q).symm (X.Φ (H₀ (c q)))
  let j₁ (q : P S) := (adjRead q).symm actualUnitAdjointModel
  let Ω := localBodyAtom S X.ζ X.η j
  let Ω₁ := localBodyAtom S X.ζ X.η j₁
  let f := readOriginalFullCurvature S Ω
  let f₁ := readOriginalFullCurvature S Ω₁
  have hTuple (i : Fin X.arity) :
      ContDiffOn ℝ ∞ (fun x => (H₀ x i : Matrix2)) X.parameterOpen :=
    (the_same_original_four_dimensional_loops_have_smooth_actual_holonomy_parameters
      (G := G) V₀ hLie hSmooth X.parameterOpen X.parameterTimeOpen (X.Q i)
      (X.smoothSlices i) X.parameter_isOpen X.time_isOpen X.time_covers_core (X.smoothQ i)).2
  have hVal : ContDiffOn ℝ ∞ (fun x => X.Φ (H₀ x)) X.parameterOpen := by
    have hEq : (fun x => X.Φ (H₀ x)) = fun x => X.Φambient (fun i => (H₀ x i : Matrix2)) := by
      funext x
      exact (X.stableΦ (H₀ x)).symm
    rw [hEq]
    exact X.smoothΦ.comp_contDiffOn (contDiffOn_pi.mpr hTuple)
  have hMaj : Continuous X.Φ := by
    have hC : Continuous (fun z : Fin X.arity → SU2 => fun i => (z i : Matrix2)) :=
      continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
    simpa only [Function.comp_def,X.stableΦ] using X.smoothΦ.continuous.comp hC
  obtain ⟨g₀,hg₀⟩ := actual_equivariant_tuple_value_has_an_attained_uniform_fiber_bound X.Φ hMaj
  have hNativej (q : P S) (hq : q ∈ tsupport X.ζ) :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,V)) ∞
        (fun p => (⟨p,j p⟩ : TotalSpace V (ASDAdjoint.Fiber S.bundle))) q := by
    obtain ⟨hqc,hcp⟩ := X.support_reads q hq
    have hqc' : q ∈ (chartAt Z X.baseChart).source := by
      simpa only [extChartAt_source] using hqc
    have hc : ContMDiffAt (𝓡 4) 𝓘(ℝ,Z) ∞ (c : P S → Z) q :=
      (contMDiffOn_extChartAt (I := 𝓡 4) (x := X.baseChart) q hqc').contMDiffAt
        ((chartAt Z X.baseChart).open_source.mem_nhds hqc')
    have hφ := (hVal (c q) hcp).contDiffAt (X.parameter_isOpen.mem_nhds hcp)
    have ht := hφ.contMDiffAt.comp q hc
    exact normalizedActualAdjoint_inverse_smoothAt S.bundle S.adjoint
      X.frameChart q (X.actualOutput_in_normalizing_chart hq)
        (fun p => X.Φ (H₀ (c p))) ht
  have hNativej₁ (q : P S) (hq : q ∈ tsupport X.ζ) :
      ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ,V)) ∞
        (fun p => (⟨p,j₁ p⟩ : TotalSpace V (ASDAdjoint.Fiber S.bundle))) q :=
    normalizedActualAdjoint_inverse_smoothAt S.bundle S.adjoint
      X.frameChart q (X.actualOutput_in_normalizing_chart hq)
      (fun _ => actualUnitAdjointModel) contMDiffAt_const
  have hOff (q : P S) (hq : q ∉ tsupport X.ζ) : X.ζ q = 0 :=
    Function.notMem_support.mp fun ht => hq (subset_closure ht)
  have hOffA (q : P S) (hq : q ∉ tsupport X.ζ) : Ω q = 0 :=
    actualInChartAtom_zero S _ _ _ q (hOff q hq)
  have hOff₁ (q : P S) (hq : q ∉ tsupport X.ζ) : Ω₁ q = 0 :=
    actualInChartAtom_zero S _ _ _ q (hOff q hq)
  have h : MemLp f 2 S.measure :=
    actualCompactInteriorAtom_has_its_old_native_L2 S hG hFrames Ω (tsupport X.ζ)
      (sameNativeBodyAtom_smooth_from_actual_local_scalar_and_adjoint S X j hNativej)
      X.compactζ.isCompact hOffA
  have h₁ : MemLp f₁ 2 S.measure :=
    actualCompactInteriorAtom_has_its_old_native_L2 S hG hFrames Ω₁ (tsupport X.ζ)
      (sameNativeBodyAtom_smooth_from_actual_local_scalar_and_adjoint S X j₁ hNativej₁)
      X.compactζ.isCompact hOff₁
  refine ⟨g₀,hg₀,hOffA,actualInChartAtom_selfDual S _ _ _ X.selfDualη,h,h₁,?_⟩
  let M := ‖X.Φ g₀‖
  have hL : ‖h.toLp f‖ ≤ M * ‖h₁.toLp f₁‖ :=
    actualInnerAtom_native_L2_norm_bounded_by_fixed_geometric_majorant S X.ζ X.η j j₁ M
      (norm_nonneg _) (fun q => (LinearIsometryEquiv.norm_map _ _).trans_le (hg₀ _))
      (fun q => (LinearIsometryEquiv.norm_map _ _).trans actualUnitAdjointModel_norm) h h₁
  have hMnonneg : 0 ≤ M := norm_nonneg (X.Φ g₀)
  have hProd : 0 ≤ M * ‖h₁.toLp f₁‖ := mul_nonneg hMnonneg (norm_nonneg _)
  have hSq : ‖h.toLp f‖^2 ≤ (M * ‖h₁.toLp f₁‖)^2 :=
    (sq_le_sq₀ (norm_nonneg _) hProd).2 hL
  have hroot : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨div_nonneg hProd (Real.sqrt_nonneg _),?_⟩
  change ‖h.toLp f‖^2 / (2 : ℝ) ≤ (M * ‖h₁.toLp f₁‖ / Real.sqrt 2)^2
  rw [div_pow,hroot]
  exact div_le_div_of_nonneg_right hSq (by norm_num)

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy


namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

open Set Filter Function Bundle Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open KnotHolonomy.ProofExecution20261113.B2853ActualLoopImageCutoffs
open KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

universe v
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- A witness uses only actual admissible geometric frames and smooth scalar
cutoffs, never a free surrogate holonomy or an assumed chart-covariance value. -/
structure ActualAtomTransportChart (S : ASDSetup.Raw.{v} disk ν omega)
    (X : Atom S) (A : ASDConfiguration.SmoothSU2Connection S.bundle) where
  frame : P S
  χ : P S → ℝ
  ψ : P S → ℝ
  colSmooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ j, ASDConfiguration.SmoothSection S.bundle (cutColumn S.bundle frame χ j)
  hLie :
    letI := S.completion.ambientCharts
    ∀ q v, plateauMatrix S.bundle frame χ ψ A q v ∈ su2
  connectionSmooth :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 4) (P S) =>
        plateauMatrix S.bundle frame χ ψ A z.proj z.snd)
  basepoints : tsupport X.ζ ⊆ complementFrameDomain S.bundle frame
  actualLoopPlateau : ∀ q ∈ originalWholeLoopImage S X,
    q ∈ complementFrameDomain S.bundle frame ∧ χ =ᶠ[𝓝 q] (fun _ => 1) ∧ ψ q = 1

private def b2853ActualChartHolonomyAt
    (S : ASDSetup.Raw.{v} disk ν omega) (X : Atom S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C : ActualAtomTransportChart S X A) (q : P S) (i : Fin X.arity) : SU2 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let c := extChartAt (𝓡 4) X.baseChart
  exact curveHolonomy (𝓡 4)
    (plateauMatrix S.bundle C.frame C.χ C.ψ A) C.hLie C.connectionSmooth
    (fun t => X.Q i (c q,t)) (X.smoothSlices i (c q))

/-- At the actual common basepoint the same normalized frame transition
conjugates the transport of each original loop. -/
private theorem b2853SameOriginalLoopsHaveTheOneDiagonalConjugator
    (S : ASDSetup.Raw.{v} disk ν omega) (X : Atom S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C D : ActualAtomTransportChart S X A)
    (q : P S) (hq : q ∈ tsupport X.ζ) (i : Fin X.arity) :
    letI := S.completion.ambientCharts
    b2853ActualChartHolonomyAt S X A D q i =
      actualNormTransitionGroup S.bundle C.frame D.frame q *
      b2853ActualChartHolonomyAt S X A C q i *
      (actualNormTransitionGroup S.bundle C.frame D.frame q)⁻¹ := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let c : P S → Z := extChartAt (𝓡 4) X.baseChart
  let Q : ℝ → P S := fun t => X.Q i (c q,t)
  have hB₀ : Q 0 = q := (X.commonBase q hq i).1
  have hB₁ : Q 1 = q := (X.commonBase q hq i).2
  have hClosed : Q 1 = Q 0 := hB₁.trans hB₀.symm
  have hUse (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Q t ∈ originalWholeLoopImage S X :=
    mem_iUnion.2 ⟨i,⟨(q,t),⟨hq,ht⟩,rfl⟩⟩
  have hChart (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Q t ∈ complementFrameDomain S.bundle C.frame ∩ complementFrameDomain S.bundle D.frame ∧
      C.χ =ᶠ[𝓝 (Q t)] (fun _ => 1) ∧ D.χ =ᶠ[𝓝 (Q t)] (fun _ => 1) ∧
      C.ψ (Q t) = 1 ∧ D.ψ (Q t) = 1 := by
    have hC := C.actualLoopPlateau (Q t) (hUse t ht)
    have hD := D.actualLoopPlateau (Q t) (hUse t ht)
    exact ⟨⟨hC.1,hD.1⟩,hC.2.1,hD.2.1,hC.2.2,hD.2.2⟩
  have hSmoothQ : ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ Q := X.smoothSlices i (c q)
  have hc := the_same_closed_native_loop_has_the_literal_normalized_frame_covariance
    S.bundle A C.frame D.frame C.χ D.χ C.ψ D.ψ C.colSmooth D.colSmooth
    C.hLie D.hLie C.connectionSmooth D.connectionSmooth Q hSmoothQ hChart hClosed
  rw [hB₀] at hc
  exact hc


end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy


namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

open Set Filter Function Bundle Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open KnotHolonomy.ProofExecution20261113.B2853ActualLoopImageCutoffs
open KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

universe v
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

def actualAtomWithTransport (S : ASDSetup.Raw.{v} disk ν omega) (X : Atom S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) (C : ActualAtomTransportChart S X A) :
    ASDClosedGraph.TwoForm S.bundle := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let c := extChartAt (𝓡 4) X.baseChart
  let H (q : P S) (i : Fin X.arity) := curveHolonomy (𝓡 4)
    (plateauMatrix S.bundle C.frame C.χ C.ψ A) C.hLie C.connectionSmooth
    (fun t => X.Q i (c q,t)) (X.smoothSlices i (c q))
  exact localBodyAtom S X.ζ X.η (fun q =>
    (normalizedActualAdjointFrame S.bundle C.frame q).symm (X.Φ (H q)))

theorem same_actual_atom_independent_of_normalized_original_transport_chart
    (S : ASDSetup.Raw.{v} disk ν omega) (X : Atom S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (C D : ActualAtomTransportChart S X A) :
    actualAtomWithTransport S X A C = actualAtomWithTransport S X A D := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  funext q
  let HC : Fin X.arity → SU2 := b2853ActualChartHolonomyAt S X A C q
  let HD : Fin X.arity → SU2 := b2853ActualChartHolonomyAt S X A D q
  by_cases hq : q ∈ tsupport X.ζ
  · have hTuple (i : Fin X.arity) :
        HD i = actualNormTransitionGroup S.bundle C.frame D.frame q * HC i *
          (actualNormTransitionGroup S.bundle C.frame D.frame q)⁻¹ :=
      b2853SameOriginalLoopsHaveTheOneDiagonalConjugator S X A C D q hq i
    have hfib :
        (normalizedActualAdjointFrame S.bundle C.frame q).symm (X.Φ HC) =
          (normalizedActualAdjointFrame S.bundle D.frame q).symm (X.Φ HD) :=
      the_same_diagonal_Φ_value_descends_to_the_same_actual_base_fiber
        S.bundle X.Φ X.equivariantΦ C.frame D.frame q HC HD hTuple
    exact congrArg (fun v : ASDAdjoint.Fiber S.bundle q =>
      X.ζ q • (X.η q).smulRight v) hfib
  · have h0 : X.ζ q = 0 := Function.notMem_support.mp fun ha => hq (subset_closure ha)
    have hC : (actualAtomWithTransport S X A C) q = 0 :=
      actualInChartAtom_zero S X.ζ X.η
        (fun p => (normalizedActualAdjointFrame S.bundle C.frame p).symm
          (X.Φ (b2853ActualChartHolonomyAt S X A C p))) q h0
    have hD : (actualAtomWithTransport S X A D) q = 0 :=
      actualInChartAtom_zero S X.ζ X.η
        (fun p => (normalizedActualAdjointFrame S.bundle D.frame p).symm
          (X.Φ (b2853ActualChartHolonomyAt S X A D p))) q h0
    exact hC.trans hD.symm
end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy


namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

open Set Filter Function Bundle Manifold
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.BoundaryTransport KnotHolonomy.Dots.Development.GaugeGeometry
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open KnotHolonomy.ProofExecution20261113.B2853ActualLoopImageCutoffs
open KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom
open scoped _root_.Topology ContDiff Manifold Bundle Matrix Matrix.Norms.Elementwise
open private complementFrameDomain complementFrameDomain_open from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
attribute [local instance] LieRing.ofAssociativeRing

universe v
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

/-- Produce a real original transport chart using the compact full loop-image
and actual determinant-normalized columns, not from a preassumed bound on Ω. -/
theorem same_actual_compact_atom_has_a_native_transport_chart
    (S : ASDSetup.Raw.{v} disk ν omega) (X : Atom S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle) :
    ∃ C : ActualAtomTransportChart S X A, C.frame = X.frameChart := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let L := originalWholeLoopImage S X
  obtain ⟨χ,ψ,_hχK,_hψK,hχ,hψ,hχU,hψU,hOne⟩ :=
    the_whole_actual_compact_loop_image_has_two_nested_smooth_cutoffs S.completion L
      (complementFrameDomain S.bundle X.frameChart) (originalWholeLoopImage_isCompact S X)
      (complementFrameDomain_open S.bundle _) (originalWholeLoopImage_inside_frame S X)
  have hCols := original_normalized_cut_column_smooth S.bundle X.frameChart χ hχ hχU
  obtain ⟨hLie,hSmooth,_⟩ :=
    the_actual_native_su2_curve_coefficient_has_a_smooth_cutoff_extension
      S.bundle X.frameChart χ ψ A hCols hψ hψU
  refine ⟨⟨X.frameChart,χ,ψ,hCols,hLie,hSmooth,X.actualOutput_in_normalizing_chart,?_⟩,rfl⟩
  intro q hq
  have hψq := hOne q hq
  have hSup : q ∈ tsupport ψ := subset_closure (by simp [Function.mem_support,hψq])
  have hLocated := hψU hSup
  refine ⟨hLocated.1,?_,hψq⟩
  filter_upwards [isOpen_interior.mem_nhds hLocated.2] with p hp
  have hp' : p ∈ {y : P S | χ y = 1} := interior_subset hp
  exact hp'

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy

namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
open Set Filter MeasureTheory Function
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom
open KnotHolonomy.ProofExecution20261113.B2853PhysicalInteriorBudget
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open scoped Topology ContDiff Manifold Bundle NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise
open private complementFrameDomain from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
universe v
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

def fixedPhysicalAtomRead (S : ASDSetup.Raw.{v} disk ν omega) (X : Atom S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (T : ASDClosedGraph.TwoForm S.bundle) : Prop :=
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  ∃ (χ ψ : P S → ℝ)
    (hLie : ∀ q v, plateauMatrix S.bundle X.frameChart χ ψ A q v ∈ su2)
    (hA : ContMDiff (𝓡 4).tangent 𝓘(ℝ,Matrix2) ∞
      (fun z : TangentBundle (𝓡 4) (P S) =>
        plateauMatrix S.bundle X.frameChart χ ψ A z.proj z.snd)),
    (∀ j, ASDConfiguration.SmoothSection S.bundle (cutColumn S.bundle X.frameChart χ j)) ∧
    tsupport χ ⊆ complementFrameDomain S.bundle X.frameChart ∧
    (∀ q ∈ originalWholeLoopImage S X, χ =ᶠ[𝓝 q] (fun _ => 1)) ∧
    (∀ q ∈ originalWholeLoopImage S X, ψ q = 1) ∧
    let c := extChartAt (𝓡 4) X.baseChart
    let H := fun (q : P S) i => curveHolonomy (𝓡 4) (plateauMatrix S.bundle X.frameChart χ ψ A)
      hLie hA (fun t => X.Q i (c q,t)) (X.smoothSlices i (c q))
    let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
    T = localBodyAtom S X.ζ X.η (fun q => (U q).symm (X.Φ (H q)))


/-- The value used by the actual fixed table is the same in every
    genuinely admissible normalized original chart with the same loop image. -/
theorem same_fixed_physical_atom_read_descends_from_every_actual_transport_chart
    (S : ASDSetup.Raw.{v} disk ν omega) (X : Atom S)
    (A : ASDConfiguration.SmoothSU2Connection S.bundle)
    (T : ASDClosedGraph.TwoForm S.bundle) (hT : fixedPhysicalAtomRead S X A T)
    (C : ActualAtomTransportChart S X A) :
    T = actualAtomWithTransport S X A C := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  obtain ⟨χ,ψ,hL,hSmooth,hCols,hχ,hGerm,hψ,ht⟩ := hT
  let C₀ : ActualAtomTransportChart S X A :=
    ⟨X.frameChart,χ,ψ,hCols,hL,hSmooth,X.actualOutput_in_normalizing_chart,
      fun q hq => ⟨originalWholeLoopImage_inside_frame S X hq,hGerm q hq,hψ q hq⟩⟩
  have hEq : T = actualAtomWithTransport S X A C₀ := ht
  exact hEq.trans (same_actual_atom_independent_of_normalized_original_transport_chart S X A C₀ C)

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy


namespace KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy
open Set Filter MeasureTheory Function
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 KnotHolonomy.FullContracts20261013.ASDSectors
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open KnotHolonomy.ProofExecution20261113.B2853NativeDeterminantFrame
open KnotHolonomy.ProofExecution20261113.B2853ActualPhysicalSelfDualAtom
open KnotHolonomy.ProofExecution20261113.B2853PhysicalInteriorBudget
open KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open scoped Topology Bundle NNReal ENNReal BigOperators Matrix Matrix.Norms.Elementwise
universe v
variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}

open private unweighted_tensor_readout from
  KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

private theorem original_pointwise_zero_tensor_has_zero_old_read
    (S : ASDSetup.Raw.{v} disk ν omega) (T : ASDClosedGraph.TwoForm S.bundle)
    (q : P S) (hq : T q = 0) :
    readOriginalFullCurvature S T q = 0 := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  unfold readOriginalFullCurvature
  rw [unweighted_tensor_readout,hq]
  simp [CFCMetricReadout.originalTensorReadout]
  funext i
  rfl

private theorem same_actual_zero_tensor_off_mask_gives_zeroLp
    (S : ASDSetup.Raw.{v} disk ν omega) (T : ASDClosedGraph.TwoForm S.bundle)
    (L : Set (P S)) :
    letI : MeasurableSpace (P S) := borel _
    ∀ hT : MemLp (readOriginalFullCurvature S T) 2 S.measure,
      (∀ q ∉ L, T q = 0) →
      ∀ᵐ q ∂S.measure, q ∉ L → hT.toLp (readOriginalFullCurvature S T) q = 0 := by
  letI : MeasurableSpace (P S) := borel _
  intro hT hOff
  filter_upwards [hT.coeFn_toLp] with q hq hn
  exact hq.trans (original_pointwise_zero_tensor_has_zero_old_read S T q (hOff q hn))

/-- The fixed reference connection is used only to choose one realization of
the same geometry-only unit comparison and one actual maximizing tuple.
Any connection gives exactly the same numerical maximum and the same unit read. -/
private theorem same_geometric_majorant_independent_of_constructed_connection
    (S : ASDSetup.Raw.{v} disk ν omega) (X : Atom S)
    (g₀ g₁ : Fin X.arity → SU2)
    (h₀ : ∀ g, ‖X.Φ g‖ ≤ ‖X.Φ g₀‖)
    (h₁ : ∀ g, ‖X.Φ g‖ ≤ ‖X.Φ g₁‖) :
    letI : MeasurableSpace (P S) := borel _
    ∀ (f : P S → ActualReadVector) (p₀ p₁ : MemLp f 2 S.measure),
      ‖X.Φ g₀‖ * ‖p₀.toLp f‖ / Real.sqrt 2 =
      ‖X.Φ g₁‖ * ‖p₁.toLp f‖ / Real.sqrt 2 := by
  letI : MeasurableSpace (P S) := borel _
  intro f p₀ p₁
  have hM := le_antisymm (h₁ g₀) (h₀ g₁)
  have hp : p₀ = p₁ := Subsingleton.elim _ _
  rw [hM,hp]

abbrev PhysicalBodyRead (S : ASDSetup.Raw.{v} disk ν omega) :=
  letI : MeasurableSpace (P S) := borel _
  Lp ActualReadVector 2 S.measure

/-- Ensure the unchanged printed coefficient expression has ordinary Nat-square
meaning under the original table's narrowed lexical context. -/
private theorem b2853_fixed_budget_ordinary_square_parses_as_nat_power
    (C : ℝ) (b : Coefficients) :
    (C^2 * ‖b‖^2) = (C ^ (2 : ℕ)) * ((‖b‖ : ℝ) ^ (2 : ℕ)) := rfl

def ComputesSameOriginalValueEnvelope (S : ASDSetup.Raw.{v} disk ν omega) (X : Atom S)
    (B : ℝ≥0) : Prop :=
  letI : MeasurableSpace (P S) := borel _
  let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
  let f₁ := readOriginalFullCurvature S
    (localBodyAtom S X.ζ X.η (fun q => (U q).symm actualUnitAdjointModel))
  ∃ g₀ : Fin X.arity → SU2, (∀ g, ‖X.Φ g‖ ≤ ‖X.Φ g₀‖) ∧
    ∃ h₁ : MemLp f₁ 2 S.measure, (B : ℝ) = ‖X.Φ g₀‖ * ‖h₁.toLp f₁‖ / Real.sqrt 2

open scoped Manifold in
private theorem original_same_core_actual_body_atom_with_fixed_geometric_envelope
    (S : ASDSetup.Raw.{v} disk ν omega) (hG : S.GeometryConditions)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S)
    (X : Atom S) :
    letI : MeasurableSpace (P S) := borel _
    ∃ M : ℝ≥0, ComputesSameOriginalValueEnvelope S X M ∧ ∀ A : ASDConfiguration.SmoothSU2Connection S.bundle,
      ∃ (T : ASDClosedGraph.TwoForm S.bundle) (H : PhysicalBodyRead S),
        fixedPhysicalAtomRead S X A T ∧
        (∀ q ∉ tsupport X.ζ, T q = 0) ∧
        ASDClosedGraph.selfDualPart S.bundle S.metricData.metric T = T ∧
        ((fun q => H q) =ᵐ[S.measure] readOriginalFullCurvature S T) ∧
        ‖H‖^2 / (2 : ℝ) ≤ (M : ℝ)^2 := by
  classical
  letI : MeasurableSpace (P S) := borel _
  let U := fun q => normalizedActualAdjointFrame S.bundle X.frameChart q
  let Uval := localBodyAtom S X.ζ X.η (fun q => (U q).symm actualUnitAdjointModel)
  let fUnit := readOriginalFullCurvature S Uval
  obtain ⟨χ₀,ψ₀,hL₀,hA₀,_hCols₀,hχ₀,_hGerm₀,hψ₀,g₀,hMax₀,_,_,_,hUnit₀,hBound₀⟩ :=
    the_same_actual_compact_interior_holonomy_atom_has_its_original_native_energy S hG hFrames X S.reference
  let M := ‖X.Φ g₀‖ * ‖hUnit₀.toLp fUnit‖ / Real.sqrt 2
  refine ⟨⟨M,hBound₀.1⟩,⟨g₀,hMax₀,hUnit₀,rfl⟩,?_⟩
  intro A
  obtain ⟨χ,ψ,hL,hA,hCols,hχ,hGerm,hψ,g₁,hMax₁,hZero,hSD,hVal,hUnit₁,_,hBound₁⟩ :=
    the_same_actual_compact_interior_holonomy_atom_has_its_original_native_energy S hG hFrames X A
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  let c := extChartAt (𝓡 4) X.baseChart
  let HH := fun (q : P S) i => curveHolonomy (𝓡 4) (plateauMatrix S.bundle X.frameChart χ ψ A)
    hL hA (fun t => X.Q i (c q,t)) (X.smoothSlices i (c q))
  let T := localBodyAtom S X.ζ X.η (fun q => (U q).symm (X.Φ (HH q)))
  let f := readOriginalFullCurvature S T
  have hM := same_geometric_majorant_independent_of_constructed_connection S X g₀ g₁
    hMax₀ hMax₁ fUnit hUnit₀ hUnit₁
  refine ⟨T,hVal.toLp f,⟨χ,ψ,hL,hA,hCols,hχ,hGerm,hψ,rfl⟩,hZero,hSD,hVal.coeFn_toLp,?_⟩
  change ‖hVal.toLp f‖^2 / (2 : ℝ) ≤ M^2
  rw [show M = _ from hM]
  exact hBound₁


/-- A catalogue is fixed before looking at any core or its connection.
For an existing table, preserve the exact fixed c whenever the genuine geometric
value is provided in its documented fixed row; new tables can use row zero. -/
theorem the_same_fixed_compact_native_interior_table_has_its_physical_energy
    (S : ASDSetup.Raw.{v} disk ν omega) (hG : S.GeometryConditions)
    (hFrames : OriginalASDSelectedSourceUsesItsActualFrames.ActualSourceFrameReads S)
    (X : ℕ → Atom S) :
    letI : MeasurableSpace (P S) := borel _
    ∃ B : ℕ → ℝ≥0,
      (∀ i, ComputesSameOriginalValueEnvelope S (X i) (B i)) ∧
      ∀ (L : Set (P S)), (∀ i, tsupport (X i).ζ ⊆ L) →
      ∀ (value : ℕ → ℝ≥0) (tame : ℕ → ℕ → ℝ≥0) (j₀ : ℕ),
        (∀ i, B i ≤ tame i j₀) →
        let c := fixedDivisor value tame
        ∃ C : ℝ, 0 ≤ C ∧ (∀ i, 0 < c i) ∧
          (∀ i, (B i : ℝ) / c i ≤ C) ∧
          ∀ a : CobordismPerturbations.ConnectionCore S,
            ∃ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
              (T : ℕ → ASDClosedGraph.TwoForm S.bundle)
              (H : ℕ → PhysicalBodyRead S) (Ω : Coefficients → PhysicalBodyRead S),
              A.val.val = CobordismPerturbations.coreConnection S a ∧
              (∀ i, fixedPhysicalAtomRead S (X i) A (T i)) ∧
              (∀ i, ASDClosedGraph.selfDualPart S.bundle S.metricData.metric (T i) = T i) ∧
              (∀ i q, q ∉ tsupport (X i).ζ → T i q = 0) ∧
              (∀ i, (fun q => H i q) =ᵐ[S.measure] readOriginalFullCurvature S (T i)) ∧
              (∀ i, ‖H i‖^2 / (2 : ℝ) ≤ (B i : ℝ)^2) ∧
              (∀ b, HasSum (fun i => (b i / c i) • H i) (Ω b)) ∧
              (∀ b, ‖Ω b‖^2 / (2 : ℝ) ≤ C^2 * ‖b‖^2) ∧
              (∀ b, ∀ᵐ q ∂S.measure, q ∉ L → Ω b q = 0) := by
  classical
  letI : MeasurableSpace (P S) := borel _
  choose B hGeomB hB using fun i => original_same_core_actual_body_atom_with_fixed_geometric_envelope S hG hFrames (X i)
  refine ⟨B,hGeomB,?_⟩
  intro L hL value tame j₀ hslot c
  let Br : ℕ → ℝ := fun i => (B i : ℝ)
  have hNonnegative (i : ℕ) : 0 ≤ Br i := (B i).coe_nonneg
  have hInv (i : ℕ) : Br i ≤ (tame i j₀ : ℝ) := by exact_mod_cast hslot i
  obtain ⟨C,hC,hc,hRat⟩ := same_fixed_body_divisor_has_its_physical_value_budget Br value tame j₀ hNonnegative hInv
  refine ⟨C,hC,hc,hRat,?_⟩
  intro a
  obtain ⟨A,F,hNativeA⟩ := actual_core_smooth_cartan_reads_the_same_weak_row S a
  choose T H hDef hOff hPlus hAE hNorm using fun i => hB i A
  have hZero (i : ℕ) : ∀ᵐ q ∂S.measure, q ∉ L → H i q = 0 := by
    filter_upwards [hAE i] with q hq h
    exact hq.trans (original_pointwise_zero_tensor_has_zero_old_read S _ _ (hOff i q (fun hq => h (hL i hq))))
  choose Ω hSum hEnergy using fun b : Coefficients =>
    same_body_coefficients_sum_in_the_normalized_exterior_energy Br c C hC hNonnegative hc hRat H hNorm b
  refine ⟨A,T,H,Ω,hNativeA.1,hDef,hPlus,hOff,hAE,hNorm,hSum,hEnergy,?_⟩
  intro b
  exact same_compact_body_sum_keeps_its_actual_zero_off_body S.measure L (fun i => b i / c i) H (Ω b) hZero (hSum b)

end KnotHolonomy.ProofExecution20261113.OriginalNativeCompactInteriorHolonomyEnergy


open private complementFrameDomain from
  KnotHolonomy.ProofExecution20261113.SmoothSU2ReferenceConstruction
