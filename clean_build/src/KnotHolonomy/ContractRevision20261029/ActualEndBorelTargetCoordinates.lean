import KnotHolonomy.ContractRevision20261029.ActualEndFixedTargetCoordinates
import KnotHolonomy.ContractRevision20261021.ActualEndBorelOneFormCoordinates

/-! Canonical Borel gluing of the actual scalar/selfdual end inverse.
The selector is exactly the retained E21 metric-coordinate selector. The
finite inverse retains all physical orientations and normalization factors.
No measurable choice of a substitute target tensor is made.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory
open scoped Topology ContDiff Manifold BigOperators

namespace KnotHolonomy.ContractRevision20261029.ActualEndBorelTargetCoordinates
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.Development.SingularAnalysis SU2HilbertTrace SU2OneForm
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 ASDAdjoint ASDSectors
open KnotHolonomy.ContractRevision20261020
open NativeEndTranslation NativeEndParameterGeometry NativeProductEndSmoothOneForm
open NativeProductEndTangentBasis NativeProductEndAdjointFrame NativeCovariantCalculus
open NativeFixedChartTensorAssembly
open KnotHolonomy.ContractRevision20261021.LocalMetricCoordinates
open KnotHolonomy.ContractRevision20261021.BorelTensorCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndFixedFiberCoordinates
open KnotHolonomy.ContractRevision20261021.ActualEndBorelOneFormCoordinates
open ActualProductEndTargetInverse ActualEndFixedTargetCoordinates

universe u
variable {K : Representative} {d : ImmersedDisk K} (G : Completion.Geometry d)
  (nu : ℕ) (z₀ : Circle) (E : FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {r : ℕ} (b : Module.Basis (Fin r) ℝ AdjointModel) (g : ASDGeometry.Metric G)

local instance : MeasurableSpace (ASDGeometry.Complement G) := borel (ASDGeometry.Complement G)
local instance : BorelSpace (ASDGeometry.Complement G) := ⟨rfl⟩

/-- Original canonical joint selection, applied to the physical scalar inverse. -/
def actualEndBorelScalarTargetCoordinates (side : Bool)
    (q : ASDGeometry.Complement G) (w : RealForm) :
    EuclideanSpace ℝ ((Fin 0 → Fin 4) × Fin r) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact actualFixedEndScalarTargetCoordinates G E J b side
    (canonicalAnchor (n := 4) AdjointModel (V := Fiber E) q) q w

/-- Original canonical joint selection, applied to the physical selfdual inverse. -/
def actualEndBorelTwoFormTargetCoordinates (side : Bool) (anchor : physicalEndOpen G side)
    (q : ASDGeometry.Complement G) (w : RealForm) :
    EuclideanSpace ℝ ((Fin 2 → Fin 4) × Fin r) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact actualFixedEndTwoFormTargetCoordinates G nu z₀ E J b g side anchor
    (canonicalAnchor (n := 4) AdjointModel (V := Fiber E) q) q w

/-- Countable gluing through the SAME selector, with measurable fixed pieces. -/
private theorem actualEndCanonicalJoint_measurable {W : Type*} [MeasurableSpace W] [Zero W]
    (side : Bool) (f : ASDGeometry.Complement G → ASDGeometry.Complement G → RealForm → W)
    (hf : ∀ a : ASDGeometry.Complement G,
      Measurable (fun z : actualFixedEndChartBase E J side a × RealForm => f a z.1.val z.2)) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    Measurable (fun z : ActualEndBase G side × RealForm =>
      f (canonicalAnchor (n := 4) AdjointModel (V := Fiber E) z.1.val) z.1.val z.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  classical
  by_cases hM : Nonempty (ASDGeometry.Complement G)
  · letI : Nonempty (ASDGeometry.Complement G) := hM
    let C := canonicalCover (n := 4) AdjointModel (V := Fiber E)
    let P : ℕ → Set (ActualEndBase G side × RealForm) := fun k =>
      {z | z.1.val ∈ nativeTensorChartBase (n := 4) AdjointModel (V := Fiber E) (C.anchor k)}
    have hP (k : ℕ) : MeasurableSet (P k) :=
      (nativeTensorChartBase_isOpen (n := 4) AdjointModel (V := Fiber E) (C.anchor k)).measurableSet.preimage
        (measurable_subtype_coe.comp measurable_fst)
    let fk : ℕ → ActualEndBase G side × RealForm → W := fun k z =>
      if hz : z ∈ P k then f (C.anchor k) z.1.val z.2 else 0
    have hsub (k : ℕ) : Measurable (fun z : P k => f (C.anchor k) z.val.1.val z.val.2) := by
      have hq : Measurable (fun z : P k => z.val.1.val) :=
        measurable_subtype_coe.comp (measurable_fst.comp measurable_subtype_coe)
      have hl : Measurable (fun z : P k =>
          (⟨z.val.1.val,⟨z.property,z.val.1.property⟩⟩ : actualFixedEndChartBase E J side (C.anchor k))) :=
        hq.subtype_mk
      exact (hf (C.anchor k)).comp
        (hl.prodMk (measurable_snd.comp measurable_subtype_coe))
    have hfk (k : ℕ) : Measurable (fk k) :=
      (hsub k).dite measurable_const (hP k)
    have hcover : ∀ z : ActualEndBase G side × RealForm, ∃ k, z ∈ P k :=
      fun z => C.covers z.1.val
    have hm := Measurable.find hfk hP hcover
    have he : (fun z : ActualEndBase G side × RealForm =>
        f (canonicalAnchor (n := 4) AdjointModel (V := Fiber E) z.1.val) z.1.val z.2) =
        fun z => fk (Nat.find (hcover z)) z := by
      funext z
      change f (C.anchor (Nat.find (hcover z))) z.1.val z.2 = _
      dsimp only [fk]
      rw [dif_pos (Nat.find_spec (hcover z))]
    simpa only [← he] using hm
  · have he : (fun z : ActualEndBase G side × RealForm =>
        f (canonicalAnchor (n := 4) AdjointModel (V := Fiber E) z.1.val) z.1.val z.2) =
        fun _ => 0 := by
      funext z
      exact (hM ⟨z.1.val⟩).elim
    rw [he]
    exact measurable_const

theorem actualEndBorelScalarTargetCoordinates_joint_measurable (side : Bool) :
    Measurable (fun z : ActualEndBase G side × RealForm =>
      actualEndBorelScalarTargetCoordinates G E J b side z.1.val z.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact actualEndCanonicalJoint_measurable G E J side
    (actualFixedEndScalarTargetCoordinates G E J b side)
    (actualFixedEndScalarTargetCoordinates_joint_measurable G E J b side)

theorem actualEndBorelTwoFormTargetCoordinates_joint_measurable
    (hnu : (nu : ℝ) ≠ 0) (side : Bool) (anchor : physicalEndOpen G side) :
    Measurable (fun z : ActualEndBase G side × RealForm =>
      actualEndBorelTwoFormTargetCoordinates G nu z₀ E J b g side anchor z.1.val z.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  exact actualEndCanonicalJoint_measurable G E J side
    (actualFixedEndTwoFormTargetCoordinates G nu z₀ E J b g side anchor)
    (actualFixedEndTwoFormTargetCoordinates_joint_measurable G nu z₀ E J b g hnu side anchor)

variable (D : ASDGeometry.MetricData G) (hD : ASDGeometry.MetricConditions G nu D)

theorem actualEndBorelScalarTargetCoordinates_reconstruct (side : Bool)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime) (w : RealForm) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
    let q := nativeProductEndPoint G side p
    actualEndBorelScalarTargetCoordinates G E J b side q w =
      WithLp.toLp 2 (fun index : (Fin 0 → Fin 4) × Fin r =>
        KnotHolonomy.ContractRevision20261021.CovariantSobolev.metricFiberCoefficient
          (n := 4) AdjointModel b q
          ((nativeProductEndHilbertFrame E side (p.1.val,p.2) hp).symm (w 0)) index.2) := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  exact actualFixedEndScalarTargetCoordinates_reconstruct G E J b side
    (canonicalAnchor (n := 4) AdjointModel (V := Fiber E) (nativeProductEndPoint G side p))
    (p.1.val,p.2) ((nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property)
    (canonicalAnchor_mem (n := 4) AdjointModel (V := Fiber E) (nativeProductEndPoint G side p)) w

theorem actualEndBorelTwoFormTargetCoordinates_reconstruct (side : Bool)
    (anchor : physicalEndOpen G side)
    (p : KnotHolonomy.Family.KnotComplement.Complement
      (ASDGeometry.endKnot (K := K) side) × Completion.PositiveTime)
    (ht : 1 < p.2.val) (w : RealForm) :
    letI := G.ambientCharts; letI := G.ambientManifold
    letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
    let hp := (nativeOpenEnd_offAxis_iff G side (p.1.val,p.2)).mpr p.1.property
    let q := nativeProductEndPoint G side p
    actualEndBorelTwoFormTargetCoordinates G nu z₀ E J b D.metric side anchor q w =
      normalizedTensorCoefficient D.metric q
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.tangentBasis AdjointModel
          (V := Fiber E) q)
        (KnotHolonomy.ContractRevision20261021.CovariantSobolev.fiberBasis (n := 4) AdjointModel b q)
        (actualProductEndSelfDualFromElectric G nu z₀ side (p.1.val,p.2) hp E D hD ht w).toContinuousMultilinearMap := by
  letI := G.ambientCharts; letI := G.ambientManifold
  letI := J.fiberBundle; letI := J.vectorBundle; letI := J.smoothBundle
  dsimp only
  exact actualFixedEndTwoFormTargetCoordinates_reconstruct G nu z₀ E J b D hD side anchor
    (canonicalAnchor (n := 4) AdjointModel (V := Fiber E) (nativeProductEndPoint G side p)) p ht
    (canonicalAnchor_mem (n := 4) AdjointModel (V := Fiber E) (nativeProductEndPoint G side p)) w

#print axioms actualEndBorelScalarTargetCoordinates_joint_measurable
#print axioms actualEndBorelTwoFormTargetCoordinates_joint_measurable
#print axioms actualEndBorelScalarTargetCoordinates_reconstruct
#print axioms actualEndBorelTwoFormTargetCoordinates_reconstruct
end KnotHolonomy.ContractRevision20261029.ActualEndBorelTargetCoordinates
end
