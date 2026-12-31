import Lean
import KnotHolonomy.ProofExecution20261113.OriginalMovingCrossFramePathsHaveTheirActualSmoothSpatialJets
import KnotHolonomy.ProofExecution20261113.OriginalCompactBodyAffineAtomFirstJet
import KnotHolonomy.ProofExecution20261113.OriginalChargedProbesOfTheSameCompactBodyAtom
import KnotHolonomy.ProofExecution20261113.OriginalCompactInteriorHolonomyNativeSupport
import KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
import KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
import KnotHolonomy.ProofExecution20261113.OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
import KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness
import KnotHolonomy.ProofExecution20261113.OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
import KnotHolonomy.ProofExecution20261113.OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport

noncomputable section
open Set Filter Function Manifold Bundle Module
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofContracts20261013.ModuliFourGeometry ASDSectors
open KnotHolonomy.Dots.Development.ImmersedCobordism
open scoped _root_.Topology ContDiff Manifold BigOperators Bundle Matrix Matrix.Norms.Elementwise
open KnotHolonomy.ProofExecution20261113
open KnotHolonomy.Analysis.SU2AngularConnection KnotHolonomy.Analysis.SU2BoundaryPlane
open KnotHolonomy.Dots.Development
open BoundaryTransport ManifoldConnections GaugeGeometry
attribute [local instance] boundaryMatrixAddCommGroup boundaryMatrixModule boundaryMatrixTopology
open KnotHolonomy.Dots.Development.HolonomyPerturbation
open B2853NativeDeterminantFrame
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 2800000
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency.types false
open KnotHolonomy.Dots.Development.FlatCorrespondence
open OriginalSmoothBodyPathsHaveTheirActualNormalizedTransport
open OriginalCompactBodyAffineAtomFirstJet
open OriginalSignedNativeTransportDuhamel

open OriginalChargedProbesOfTheSameCompactBodyAtom
open OriginalCrossFramePathsHaveTheirSameActualPhysicalDuhamel
open private signedPair ambientSmooth from KnotHolonomy.ProofExecution20261113.OriginalChargedProbesOfTheSameCompactBodyAtom
open OriginalMovingCrossFramePathsHaveTheirActualSmoothSpatialJets
open private actualRead actualRead_eq actualRead_injective from KnotHolonomy.ProofExecution20261113.OriginalSU2WeakGaugeRowsHaveTheirActualMatrixAlgebra
attribute [local instance] LieRing.ofAssociativeRing
open MeasureTheory B2853ActualPhysicalSelfDualAtom
open OriginalUnweightedCoreCurvaturesConvergeOnTheirActualSignedEndPieces
open B2853NativeMovingLoops B2853ActualLoopImageCutoffs
open private regular_end_bump from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalEndStripCutoffsMultiplyEveryNativeJetWithUniformLocalEnergy
open private originalMetricVolume_hasFinitePositiveNeighborhoods from KnotHolonomy.ProofExecution20261113.OriginalASDPhysicalGaugeWeightedCore
open private unweighted_tensor_readout from KnotHolonomy.ProofExecution20261113.OriginalASDClosedAdjointJetsHaveTheirActualWeakWitness

namespace KnotHolonomy.ProofExecution20261113.OriginalMovingChargedProbesHaveTheirActualLocalIntegral
universe u

private theorem nonInner {u v x y : ℂ} {δ : ℝ}
    (hd : 0 < δ) (hs : 2*δ ≤ 4*u.im^2)
    (hn : ¬ ∃ w : ℂ, x = (1-u^2)*w ∧ y = (1-v^2)*w) :
    (1-v^2)*x + (u^2-1)*y ≠ 0 := by
  have h0 : (1:ℂ) - u^2 ≠ 0 := by
    intro he
    have h : (u-1)*(u+1) = 0 := by linear_combination -he
    rcases mul_eq_zero.mp h with h|h
    · rw [sub_eq_zero.mp h] at hs; simp at hs; linarith
    · rw [eq_neg_of_add_eq_zero_left h] at hs; simp at hs; linarith
  intro hz
  apply hn
  refine ⟨x/(1-u^2), by rw [← mul_div_assoc, mul_comm, mul_div_cancel_right₀ _ h0], ?_⟩
  rw [← mul_div_assoc,eq_div_iff h0]
  linear_combination -hz

def ExpectedMovingChargedPairB3070 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (u₀ : ASDAdjoint.CovariantTensor S.bundle 1),
    let uPhys : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • u₀ q
    ActualSmoothPhysicalDirection S uPhys →
    ∀ (V : Set (Model 4)) (W : Set (Model 4 × ℝ))
      (Q : Fin 2 → Model 4 × ℝ → PhysicalPoint S) (q : Model 4 → PhysicalPoint S)
      (a : NativePatch S.bundle),
      IsOpen V → IsOpen W → V ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      (∀ k, ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (Q k) W) →
      (∀ k x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q k (x,t))) →
      (∀ x ∈ V, q x ∈ active S.bundle a ∧ ∀ k, Q k (x,0) = q x ∧ Q k (x,1) = q x) →
    ∃ (h : Model 4 → ℝ → Fin 2 → Matrix2) (D : Model 4 → Fin 2 → Matrix2),
      (∀ p ∈ V, HasDerivAt (h p) (D p) 0 ∧
        ∀ k, ∃ L : NativeAffineTransport S A u₀ (fun t => Q k (p,t)) a,
          (∀ r, h p r k = (L.P r a 1 : Matrix2)) ∧
          D p k = -(h p 0 k * (∫ s in (0:ℝ)..1, matrixTimeExtend L.U s))) ∧
      ∀ p ∈ V, ∀ (u₁ u₂ x y : ℂ) (c d δ : ℝ),
        u₁ * star u₁ = 1 → u₂ * star u₂ = 1 → 0 < δ → 2*δ ≤ 4*u₁.im^2 →
        h p 0 0 = normalDiag u₁ → h p 0 1 = normalDiag u₂ →
        D p 0 * star (h p 0 0) = c • H + X x →
        D p 1 * star (h p 0 1) = d • H + X y →
        (¬ ∃ w : ℂ, x = (1-u₁^2)*w ∧ y = (1-u₂^2)*w) →
        let z := (1-u₂^2)*x + (u₁^2-1)*y
        z ≠ 0 ∧ ∀ b : Bool,
          let Z := fun v => fderiv ℝ (chargedAmbient (0 : Fin 2) 1 δ b) (h v 0) (D v)
          ContDiffOn ℝ ∞ Z V ∧
          ASDAdjoint.modelMatrix (Z p) =
            X (if b then (if 0 ≤ u₁.im then Complex.I else -Complex.I)*z else z) ∧
          ∀ v ∈ V, HasDerivAt (fun r => chargedAmbient (0 : Fin 2) 1 δ b (h v r)) (Z v) 0

theorem the_real_moving_pair_has_both_charged_derivatives_on_the_same_actual_tuple :
    ExpectedMovingChargedPairB3070.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  intro A u₀ uPhys hu V W Q q a hV hW hVW hQ hc hEnd
  have hbase (k : Fin 2) (x) (hx : x ∈ V) :
      Q k (x,0) ∈ active S.bundle a ∧ Q k (x,1) ∈ active S.bundle a := by
    obtain ⟨ha,he⟩ := hEnd x hx
    rw [(he k).1,(he k).2]
    exact ⟨ha,ha⟩
  choose h' D' hr using fun k =>
    the_original_moving_endpoint_and_its_right_translated_duhamel_jet_are_smooth
      S A u₀ hu V W (Q k) hV hW hVW (hQ k) (hc k) a a (hbase k)
  let h := fun (p : Model 4) (r : ℝ) (k : Fin 2) => h' k (p,r)
  let D := fun (p : Model 4) (k : Fin 2) => D' k p
  have hd (p) (hp : p ∈ V) : HasDerivAt (h p) (D p) 0 := by
    apply hasDerivAt_pi.mpr
    intro k
    obtain ⟨L,_,_,hle,_⟩ := (hr k).2.2.2 p hp
    exact hle
  refine ⟨h,D,?_,?_⟩
  · intro p hp
    refine ⟨hd p hp,?_⟩
    intro k
    obtain ⟨L,hk,hD,_⟩ := (hr k).2.2.2 p hp
    exact ⟨L,hk,hD⟩
  intro p hp u₁ u₂ x y c d δ hu₁ hu₂ hδ hs he hf hpx hpy hn z
  refine ⟨nonInner hδ hs hn,?_⟩
  intro b
  let G := chargedAmbient (0:Fin 2) 1 δ b
  let Z := fun v => fderiv ℝ G (h v 0) (D v)
  have hG : ContDiff ℝ ∞ G := ambientSmooth (0:Fin 2) 1 δ hδ b
  have hH : ContDiffOn ℝ ∞ (fun v => h v 0) V := by
    apply contDiffOn_pi.mpr
    intro k
    have hl : ContDiff ℝ ∞ (fun p : Model 4 => (p,(0:ℝ))) :=
      contDiff_id.prodMk contDiff_const
    have hmv : MapsTo (fun p : Model 4 => (p,(0:ℝ))) V (V ×ˢ Set.univ) :=
      fun _ hv => ⟨hv,mem_univ _⟩
    exact (hr k).1.comp hl.contDiffOn hmv
  have hD : ContDiffOn ℝ ∞ D V :=
    contDiffOn_pi.mpr fun k => (hr k).2.1
  have hDG : ContDiff ℝ ∞ (fderiv ℝ G) := hG.fderiv_right (by simp)
  have hZ : ContDiffOn ℝ ∞ Z V :=
    (hDG.contDiffOn.comp hH (show MapsTo (fun v => h v 0) V Set.univ from
      fun _ _ => mem_univ _)).clm_apply hD
  have hW0 : ASDAdjoint.modelMatrix (Z p) =
      X (if b then (if 0 ≤ u₁.im then Complex.I else -Complex.I)*z else z) :=
    signedPair 0 1 δ hδ b (h p 0) (D p) u₁ u₂ x y c d hu₁ hu₂ hs he hf hpx hpy
  exact ⟨hZ,hW0,fun v hv =>
    ((hG.differentiable (by simp) (h v 0)).hasFDerivAt.comp_hasDerivAt 0 (hd v hv))⟩

variable {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
open PhysicalTangentMetric PhysicalTangent OriginalASDSelectedSourceUsesItsActualFrames

def smoothPhysicalTest (S : ASDSetup.Raw.{u} disk ν omega)
    (η : ASDGeometry.TwoForm S.completion) : Prop :=
  letI := S.completion.ambientCharts
  ∀ (o : PhysicalPoint S) (ix : Fin 2 → Fin 4),
    let χ := extChartAt (𝓡 4) o
    ContDiffOn ℝ ∞ (fun z : Model 4 =>
      η (χ.symm z) (fun j => chartFrame o z (ix j))) χ.target

def readAt (S : ASDSetup.Raw.{u} disk ν omega)
    (a : NativePatch S.bundle) (η : ASDGeometry.TwoForm S.completion)
    (q : PhysicalPoint S) : ASDAdjoint.AdjointModel →ₗ[ℝ] ActualReadVector := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let U := (normalizedActualAdjointFrame S.bundle a.center q).symm.toLinearEquiv
  let F : ASDAdjoint.AdjointModel →ₗ[ℝ] ContinuousMultilinearMap ℝ
      (fun _ : Fin 2 => TangentSpace (𝓡 4) q) (ASDAdjoint.Fiber S.bundle q) :=
    { toFun := fun z => ((η q).smulRight (U z)).toContinuousMultilinearMap
      map_add' := by
        intro x y
        apply ContinuousMultilinearMap.ext
        intro v
        change η q v • U (x+y) = η q v • U x + η q v • U y
        rw [map_add,smul_add]
      map_smul' := by
        intro t x
        apply ContinuousMultilinearMap.ext
        intro v
        change η q v • U (t • x) = t • (η q v • U x)
        rw [map_smul,smul_comm] }
  exact (CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis).comp F

def normalizedL (S : ASDSetup.Raw.{u} disk ν omega)
    (a : NativePatch S.bundle) (η : ASDGeometry.TwoForm S.completion)
    (ψ₀ : PhysicalPoint S → ActualReadVector) (q : PhysicalPoint S) :
    ASDAdjoint.AdjointModel →L[ℝ] ℝ :=
  (innerSL ℝ ((S.weight q)⁻¹ • ψ₀ q)).comp (readAt S a η q).toContinuousLinearMap

private theorem read_cut (S : ASDSetup.Raw.{u} disk ν omega)
    (a : NativePatch S.bundle) (η : ASDGeometry.TwoForm S.completion)
    (ζ : PhysicalPoint S → ℝ) (Z : PhysicalPoint S → ASDAdjoint.AdjointModel)
    (q : PhysicalPoint S) :
    readOriginalFullCurvature S (localBodyAtom S ζ η
      (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (Z v))) q =
      ζ q • readAt S a η q (Z q) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI := S.adjoint.fiberBundle
  letI := S.adjoint.vectorBundle
  letI := S.adjoint.smoothBundle
  let T := localBodyAtom S ζ η
    (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (Z v))
  have e := unweighted_tensor_readout ASDDomains.coefficientBasis S.metricData.metric
    (fun z => (T z).toContinuousMultilinearMap) q
  refine e.trans ?_
  let R := CFCMetricReadout.originalTensorReadout (V := ASDAdjoint.Fiber S.bundle) (p := 2)
    ASDAdjoint.AdjointModel S.metricData.metric q ASDDomains.coefficientBasis
  let J := (normalizedActualAdjointFrame S.bundle a.center q).symm (Z q)
  exact map_smul R (ζ q) ((η q).smulRight J).toContinuousMultilinearMap

private theorem read_pair (S : ASDSetup.Raw.{u} disk ν omega)
    (a : NativePatch S.bundle) (η : ASDGeometry.TwoForm S.completion)
    (ψ₀ : PhysicalPoint S → ActualReadVector)
    (ζ : PhysicalPoint S → ℝ) (Z : PhysicalPoint S → ASDAdjoint.AdjointModel)
    (q : PhysicalPoint S) :
    inner ℝ (ψ₀ q) ((S.weight q)⁻¹ • readOriginalFullCurvature S (localBodyAtom S ζ η
      (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (Z v))) q) =
      ζ q * normalizedL S a η ψ₀ q (Z q) := by
  rw [read_cut]
  change _ = ζ q * inner ℝ ((S.weight q)⁻¹ • ψ₀ q) (readAt S a η q (Z q))
  rw [inner_smul_right,inner_smul_right,inner_smul_left]
  simp only [conj_trivial]
  ring

private theorem spanX (r s : ℝ) (z v : ℂ) :
    X (r • z + s • v) = r • X z + s • X v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [X,Complex.real_smul,Matrix.smul_apply]
  all_goals ring

private theorem twoSigns (z u w : ℂ) (hz : z ≠ 0) :
    ∃ r s : ℝ, w = r • z + s • ((if 0 ≤ u.im then Complex.I else -Complex.I)*z) := by
  let t := w / z
  have e : (t.re : ℂ)*z + (t.im : ℂ)*(Complex.I*z) = w := by
    rw [← mul_assoc,← add_mul, Complex.re_add_im]
    exact div_mul_cancel₀ w hz
  by_cases h : 0 ≤ u.im
  · exact ⟨t.re,t.im,by rw [if_pos h,Complex.real_smul,Complex.real_smul,e]⟩
  · refine ⟨t.re,-t.im,?_⟩
    rw [if_neg h,Complex.real_smul,Complex.real_smul,Complex.ofReal_neg,neg_mul Complex.I z,neg_mul_neg,e]

private theorem sign_in_actual_read (L : ASDAdjoint.AdjointModel →L[ℝ] ℝ)
    (Z : Bool → ASDAdjoint.AdjointModel) (z u : ℂ) (hz : z ≠ 0)
    (e : ∀ b : Bool, ASDAdjoint.modelMatrix (Z b) =
      X (if b then (if 0 ≤ u.im then Complex.I else -Complex.I)*z else z))
    (hw : ∃ (w : ℂ) (Y : ASDAdjoint.AdjointModel), ASDAdjoint.modelMatrix Y = X w ∧ L Y ≠ 0) :
    ∃ (b : Bool) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ 0 < σ * L (Z b) := by
  have h : ∃ b, L (Z b) ≠ 0 := by
    by_contra! hall
    obtain ⟨w,Y,hY,hpos⟩ := hw
    obtain ⟨r,s,h⟩ := twoSigns z u w hz
    have eq : Y = r • Z false + s • Z true := by
      apply actualRead_injective
      rw [map_add,map_smul,map_smul,actualRead_eq,actualRead_eq,actualRead_eq]
      change ASDAdjoint.modelMatrix Y = r • ASDAdjoint.modelMatrix (Z false) +
        s • ASDAdjoint.modelMatrix (Z true)
      rw [hY,h,spanX,e false,e true] <;> rfl
    exact hpos (by rw [eq,map_add,map_smul,map_smul,hall,hall,smul_zero,smul_zero,add_zero])
  obtain ⟨b,hb⟩ := h
  rcases lt_or_gt_of_ne hb with hn|hp
  · exact ⟨b,-1,Or.inr rfl,by rw [neg_one_mul]; exact neg_pos.mpr hn⟩
  · exact ⟨b,1,Or.inl rfl,by rw [one_mul]; exact hp⟩

private theorem cut_sign (S : ASDSetup.Raw.{u} disk ν omega) :
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (PhysicalPoint S) := borel _
    S.GeometryConditions →
    ∀ (p : PhysicalPoint S) (U : Set (PhysicalPoint S)) (f : PhysicalPoint S → ℝ) (σ : ℝ),
      IsOpen U → p ∈ U → ContinuousOn f U → 0 < σ * f p →
      ∃ ζ : PhysicalPoint S → ℝ,
        ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ζ ∧ HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧
        (∀ v, 0 ≤ ζ v) ∧ (∀ᶠ v in 𝓝 p, ζ v = 1) ∧
        (∀ v ∈ tsupport ζ, 0 < σ * f v) ∧
        Continuous (fun v => ζ v * f v) ∧ Integrable (fun v => ζ v * f v) S.measure ∧
        0 < σ * (∫ v, ζ v * f v ∂S.measure) := by
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  letI : BorelSpace (PhysicalPoint S) := ⟨rfl⟩
  letI := S.completion.ambientT2
  intro hGeom p U f σ ho hp hf hfp
  obtain ⟨hfμ,hpμ⟩ := originalMetricVolume_hasFinitePositiveNeighborhoods S hGeom
  letI : IsLocallyFiniteMeasure (S.measure : Measure (PhysicalPoint S)) := hfμ
  letI : Measure.IsOpenPosMeasure (S.measure : Measure (PhysicalPoint S)) := hpμ
  let V := U ∩ (fun v => σ * f v) ⁻¹' Ioi 0
  have hV : IsOpen V :=
    (continuousOn_const.mul hf).isOpen_inter_preimage ho isOpen_Ioi
  obtain ⟨ρ,K,hρ,hK,hρK,hKV,hρ1⟩ :=
    regular_end_bump S.completion p V hV ⟨hp,hfp⟩
  let ζ := fun v => ρ v * ρ v
  have hζ : ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ζ := hρ.mul hρ
  have hζ1 : ∀ᶠ v in 𝓝 p, ζ v = 1 := hρ1.mono fun v hv => by simp [ζ,hv]
  have hζ0 : ∀ v, 0 ≤ ζ v := fun v => mul_self_nonneg _
  have hsub : tsupport ζ ⊆ K := by
    refine closure_minimal ?_ hK.isClosed
    intro v hv
    apply hρK
    apply subset_closure
    exact show ρ v ≠ 0 from fun hv0 => hv (by simp [ζ,hv0])
  have hu : tsupport ζ ⊆ U := fun _ hv => (hKV (hsub hv)).1
  have hstrict : ∀ v ∈ tsupport ζ, 0 < σ * f v := fun _ hv => (hKV (hsub hv)).2
  have hcp : HasCompactSupport ζ := hK.of_isClosed_subset (isClosed_tsupport _) hsub
  have hcont : Continuous (fun v => ζ v * f v) := by
    apply continuous_iff_continuousAt.mpr
    intro v
    by_cases hv : v ∈ tsupport ζ
    · exact hζ.continuous.continuousAt.mul (hf.continuousAt (ho.mem_nhds (hu hv)))
    · have hn : ∀ᶠ w in 𝓝 v, w ∉ tsupport ζ := (isClosed_tsupport ζ).isOpen_compl.mem_nhds hv
      apply (show ContinuousAt (fun _ : PhysicalPoint S => (0:ℝ)) v from continuousAt_const).congr
      filter_upwards [hn] with w hw
      have he : ζ w = 0 := by
        by_contra h
        exact hw (subset_closure (show w ∈ support ζ from h))
      simp [he]
  have hi : Integrable (fun v => ζ v * f v) S.measure :=
    hcont.integrable_of_hasCompactSupport (hcp.mul_right)
  refine ⟨ζ,hζ,hcp,hu,hζ0,hζ1,hstrict,hcont,hi,?_⟩
  rw [← integral_const_mul]
  have hn : ∀ v, 0 ≤ σ * (ζ v * f v) := by
    intro v
    by_cases hv : ζ v = 0
    · simp [hv]
    rw [mul_left_comm]
    exact mul_nonneg (hζ0 v) (hstrict v (subset_closure (show v ∈ support ζ from hv))).le
  have hpos : IsOpen {v | 0 < σ * (ζ v * f v)} :=
    isOpen_lt continuous_const (continuous_const.mul hcont)
  apply (integral_pos_iff_support_of_nonneg hn (hi.const_mul σ)).2
  have he : p ∈ {v | 0 < σ * (ζ v * f v)} := by
    change 0 < σ * (ζ p * f p)
    rwa [hζ1.self_of_nhds,one_mul]
  exact lt_of_lt_of_le (hpos.measure_pos S.measure ⟨p,he⟩) (measure_mono
    (show {v | 0 < σ * (ζ v * f v)} ⊆ support (fun v => σ * (ζ v * f v)) from
      fun _ hv => ne_of_gt hv))

def ExpectedSignedNormalizedBodyIntegralB3070 : Prop :=
  ∀ {K : Representative} {disk : ImmersedDisk K} {ν : ℕ} {omega : ℝ}
    (S : ASDSetup.Raw.{u} disk ν omega),
    letI := S.completion.ambientCharts
    letI := S.completion.ambientManifold
    letI : MeasurableSpace (PhysicalPoint S) := borel _
    S.GeometryConditions →
    ∀ (A : ASDConfiguration.SmoothSU2Connection S.bundle)
      (u₀ : ASDAdjoint.CovariantTensor S.bundle 1),
    let uPhys : ASDAdjoint.CovariantTensor S.bundle 1 := fun q => S.weight q • u₀ q
    ActualSmoothPhysicalDirection S uPhys →
    ∀ (V : Set (Model 4)) (W : Set (Model 4 × ℝ))
      (Q : Fin 2 → Model 4 × ℝ → PhysicalPoint S) (q : Model 4 → PhysicalPoint S)
      (a : NativePatch S.bundle),
      IsOpen V → IsOpen W → V ×ˢ Icc (0 : ℝ) 1 ⊆ W →
      (∀ k, ContMDiffOn 𝓘(ℝ, Model 4 × ℝ) (𝓡 4) ∞ (Q k) W) →
      (∀ k x, ContMDiff 𝓘(ℝ,ℝ) (𝓡 4) ∞ (fun t => Q k (x,t))) →
      (∀ x ∈ V, q x ∈ active S.bundle a ∧ ∀ k, Q k (x,0) = q x ∧ Q k (x,1) = q x) →
    ∃ (h : Model 4 → ℝ → Fin 2 → Matrix2) (D : Model 4 → Fin 2 → Matrix2),
      (∀ p ∈ V, HasDerivAt (h p) (D p) 0 ∧
        ∀ k, ∃ L : NativeAffineTransport S A u₀ (fun t => Q k (p,t)) a,
          (∀ r, h p r k = (L.P r a 1 : Matrix2)) ∧
          D p k = -(h p 0 k * (∫ s in (0:ℝ)..1, matrixTimeExtend L.U s))) ∧
      ∀ (o : PhysicalPoint S) (U : Set (PhysicalPoint S)),
        let χ := extChartAt (𝓡 4) o
        IsOpen U → U ⊆ χ.source → MapsTo χ U V → (∀ v ∈ U, q (χ v) = v) →
        ∀ (p : PhysicalPoint S), p ∈ U →
        ∀ (η : ASDGeometry.TwoForm S.completion) (ψ₀ : PhysicalPoint S → ActualReadVector),
          (∀ v, ASDGeometry.hodgeAt S.completion S.metricData.metric v (η v) = η v) →
          smoothPhysicalTest S η →
          let L := normalizedL S a η ψ₀
          ContinuousOn L U →
          (∃ (w : ℂ) (Y : ASDAdjoint.AdjointModel), ASDAdjoint.modelMatrix Y = X w ∧ L p Y ≠ 0) →
          ∀ (u₁ u₂ x y : ℂ) (c d δ : ℝ),
            u₁ * star u₁ = 1 → u₂ * star u₂ = 1 → 0 < δ → 2*δ ≤ 4*u₁.im^2 →
            h (χ p) 0 0 = normalDiag u₁ → h (χ p) 0 1 = normalDiag u₂ →
            D (χ p) 0 * star (h (χ p) 0 0) = c • H + X x →
            D (χ p) 1 * star (h (χ p) 0 1) = d • H + X y →
            (¬ ∃ w : ℂ, x = (1-u₁^2)*w ∧ y = (1-u₂^2)*w) →
            ∃ (b : Bool) (σ : ℝ) (ζ : PhysicalPoint S → ℝ),
              let Z := fun x => fderiv ℝ (chargedAmbient (0 : Fin 2) 1 δ b) (h x 0) (D x)
              let T := localBodyAtom S ζ η
                (fun v => (normalizedActualAdjointFrame S.bundle a.center v).symm (Z (χ v)))
              let f := fun v => inner ℝ (ψ₀ v) ((S.weight v)⁻¹ • readOriginalFullCurvature S T v)
              (σ = 1 ∨ σ = -1) ∧ ContMDiff (𝓡 4) 𝓘(ℝ,ℝ) ∞ ζ ∧
              HasCompactSupport ζ ∧ tsupport ζ ⊆ U ∧ (∀ v, 0 ≤ ζ v) ∧
              (∀ᶠ v in 𝓝 p, ζ v = 1) ∧
              ASDClosedGraph.selfDualPart S.bundle S.metricData.metric T = T ∧
              (∀ v ∈ U, HasDerivAt
                (fun r => chargedAmbient (0 : Fin 2) 1 δ b (h (χ v) r)) (Z (χ v)) 0) ∧
              (∀ v, f v = ζ v * L v (Z (χ v))) ∧
              (∀ v ∈ tsupport ζ, 0 < σ * L v (Z (χ v))) ∧
              Continuous f ∧ Integrable f S.measure ∧ 0 < σ * (∫ v, f v ∂S.measure)

theorem the_actual_normalized_body_pair_has_a_strict_local_integral :
    ExpectedSignedNormalizedBodyIntegralB3070.{u} := by
  intro K disk ν omega S
  letI := S.completion.ambientCharts
  letI := S.completion.ambientManifold
  letI : MeasurableSpace (PhysicalPoint S) := borel _
  intro hGeom A u₀ uPhys hu V W Q q a hV hW hVW hQ hc hEnd
  obtain ⟨h,D,hD,ht⟩ := the_real_moving_pair_has_both_charged_derivatives_on_the_same_actual_tuple
    S A u₀ hu V W Q q a hV hW hVW hQ hc hEnd
  refine ⟨h,D,hD,?_⟩
  intro o U χ hU hχ hmaps hq p hp η ψ₀ hsd hη L hL hw
  intro u₁ u₂ x y c d δ hu₁ hu₂ hδ hs he hf hpx hpy hn
  obtain ⟨hz,pair⟩ := ht (χ p) (hmaps hp) u₁ u₂ x y c d δ hu₁ hu₂ hδ hs he hf hpx hpy hn
  let g := fun (b : Bool) (v : PhysicalPoint S) =>
    fderiv ℝ (chargedAmbient (0 : Fin 2) 1 δ b) (h (χ v) 0) (D (χ v))
  obtain ⟨b,σ,hσ,hpos⟩ := sign_in_actual_read (L p) (fun b => g b p)
    _ u₁ hz (fun b => (pair b).2.1) hw
  have hg : ContinuousOn (g b) U :=
    (pair b).1.continuousOn.comp ((continuousOn_extChartAt o).mono hχ) hmaps
  let f := fun v => L v (g b v)
  have hfc : ContinuousOn f U := hL.clm_apply hg
  obtain ⟨ζ,hζ,hcp,hu',hnn,h1,hstrict,hcont,hi,hint⟩ :=
    cut_sign S hGeom p U f σ hU hp hfc hpos
  refine ⟨b,σ,ζ,?_⟩
  intro Z T F
  have e : ∀ v, F v = ζ v * f v := read_pair S a η ψ₀ ζ (g b)
  refine ⟨hσ,hζ,hcp,hu',hnn,h1,actualInChartAtom_selfDual S ζ η _ hsd,
    fun v hv => (pair b).2.2 _ (hmaps hv),e,hstrict,?_⟩
  rw [show F = (fun v => ζ v * f v) from funext e]
  exact ⟨hcont,hi,hint⟩

#print axioms the_real_moving_pair_has_both_charged_derivatives_on_the_same_actual_tuple
#print axioms the_actual_normalized_body_pair_has_a_strict_local_integral
end KnotHolonomy.ProofExecution20261113.OriginalMovingChargedProbesHaveTheirActualLocalIntegral
