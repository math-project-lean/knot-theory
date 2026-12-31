import KnotHolonomy.Handoff20261011.TargetConvention
import KnotHolonomy.Family.KnotExteriorPeripheralLoops
import KnotHolonomy.Family.KnotComplementPathConnected
import KnotHolonomy.Family.DoubleTwistCanonicalPeripheral

/-!
# Actual peripheral-loop images and exact basepoint transport to the fixed target

The existing source meridian and corrected preferred longitude are mapped by
an actual complement homeomorphism. A genuine path in the target complement
then joins the transported point to its existing canonical peripheral point.
All conjugations retain that path. These source-loop images are not asserted
to be the target's canonical positive meridian or preferred longitude.
-/

noncomputable section
open Set Function Topology
open scoped Manifold ContDiff BigOperators
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace KnotHolonomy.Handoff20261011.TargetPeripheralTransport

open KnotHolonomy.Unknotting
open KnotHolonomy.Family
open TargetConvention
open KnotExteriorPeripheralLoops

/-- The existing source peripheral point in the actual source complement. -/
def sourcePeripheralPoint (m : ℕ) :
    KnotComplement.Complement (OrientedDoubleTwistEmbedding.actualRepresentative m) :=
  KnotExterior.exteriorInclusion _ (KnotExterior.boundaryPoint _)

/-- The existing target peripheral point, not a newly transported replacement. -/
def targetPeripheralPoint (m : ℕ) : KnotComplement.Complement (targetRepresentative m) :=
  KnotExterior.exteriorInclusion _ (KnotExterior.boundaryPoint _)

/-- The actual image point before changing the basepoint. -/
def transportedPeripheralPoint (m : ℕ) (hm : 2 ≤ m) :
    KnotComplement.Complement (targetRepresentative m) :=
  actualTargetComplementHomeomorph m hm (sourcePeripheralPoint m)

/-- An actual joining path supplied by the native knot-complement construction. -/
def targetBasepointPath (m : ℕ) (hm : 2 ≤ m) :
    Path (transportedPeripheralPoint m hm) (targetPeripheralPoint m) :=
  KnotComplementPathConnected.path (targetRepresentative m)
    (transportedPeripheralPoint m hm) (targetPeripheralPoint m)

/-- Map an ordinary source loop by the actual source-to-target complement map. -/
def transportSourceLoop (m : ℕ) (hm : 2 ≤ m)
    (γ : Path (sourcePeripheralPoint m) (sourcePeripheralPoint m)) :
    Path (transportedPeripheralPoint m hm) (transportedPeripheralPoint m hm) :=
  γ.map (actualTargetComplementHomeomorph m hm).continuous

@[simp] theorem transportSourceLoop_apply (m : ℕ) (hm : 2 ≤ m)
    (γ : Path (sourcePeripheralPoint m) (sourcePeripheralPoint m)) (t : unitInterval) :
    transportSourceLoop m hm γ t = actualTargetComplementHomeomorph m hm (γ t) := rfl

/-- Ordinary path reversal commutes with the actual geometric transport. -/
theorem transportSourceLoop_symm (m : ℕ) (hm : 2 ≤ m)
    (γ : Path (sourcePeripheralPoint m) (sourcePeripheralPoint m)) :
    transportSourceLoop m hm γ.symm = (transportSourceLoop m hm γ).symm := rfl

/-- Ordinary concatenation retains its actual order before passing to pi1. -/
theorem transportSourceLoop_trans (m : ℕ) (hm : 2 ≤ m)
    (γ δ : Path (sourcePeripheralPoint m) (sourcePeripheralPoint m)) :
    transportSourceLoop m hm (γ.trans δ) =
      (transportSourceLoop m hm γ).trans (transportSourceLoop m hm δ) :=
  Path.map_trans γ δ (actualTargetComplementHomeomorph m hm).continuous

/-- Conjugate an actual transported loop to the existing target peripheral point. -/
def transportSourceLoopAtTargetPoint (m : ℕ) (hm : 2 ≤ m)
    (γ : Path (sourcePeripheralPoint m) (sourcePeripheralPoint m)) :
    Path (targetPeripheralPoint m) (targetPeripheralPoint m) :=
  ((targetBasepointPath m hm).symm.trans (transportSourceLoop m hm γ)).trans
    (targetBasepointPath m hm)

/-- Actual pi1 equivalence with both canonical peripheral basepoints, using the supplied path. -/
def canonicalBasedGroupTransport (m : ℕ) (hm : 2 ≤ m) :
    ComplementGroup (OrientedDoubleTwistEmbedding.actualRepresentative m) ≃*
      ComplementGroup (targetRepresentative m) :=
  (actualTargetBasedGroupEquiv m hm (sourcePeripheralPoint m)).trans
    (FundamentalGroup.fundamentalGroupMulEquivOfPath (targetBasepointPath m hm))

/-- The exact inverse-path/loop/path formula, in Mathlib's actual concatenation convention. -/
theorem canonicalBasedGroupTransport_pathClass (m : ℕ) (hm : 2 ≤ m)
    (γ : Path (sourcePeripheralPoint m) (sourcePeripheralPoint m)) :
    canonicalBasedGroupTransport m hm (FundamentalGroup.fromPath ⟦γ⟧) =
      FundamentalGroup.fromPath ⟦transportSourceLoopAtTargetPoint m hm γ⟧ := by
  change Path.Homotopic.Quotient.trans ⟦(targetBasepointPath m hm).symm⟧
      (Path.Homotopic.Quotient.trans ⟦transportSourceLoop m hm γ⟧ ⟦targetBasepointPath m hm⟧) =
    Path.Homotopic.Quotient.trans
      (Path.Homotopic.Quotient.trans ⟦(targetBasepointPath m hm).symm⟧
        ⟦transportSourceLoop m hm γ⟧) ⟦targetBasepointPath m hm⟧
  exact (Path.Homotopic.Quotient.trans_assoc _ _ _).symm

/-- Source inversion maps to inversion; it does not yet identify the target positive meridian. -/
theorem canonicalBasedGroupTransport_inv (m : ℕ) (hm : 2 ≤ m)
    (g : ComplementGroup (OrientedDoubleTwistEmbedding.actualRepresentative m)) :
    canonicalBasedGroupTransport m hm g⁻¹ = (canonicalBasedGroupTransport m hm g)⁻¹ :=
  map_inv (canonicalBasedGroupTransport m hm) g

/-- An existing ordinary preferred-source loop using the actual calibrated correction integer. -/
def sourcePreferredLongitudeLoop (m : ℕ) :
    Path (sourcePeripheralPoint m) (sourcePeripheralPoint m) :=
  (KnotFramingCorrection.correctedTorusLoop (DoubleTwistCanonicalPeripheral.correctionInteger m)).map
    (KnotBoundaryTorus.boundaryToComplement_continuous (OrientedDoubleTwistEmbedding.actualRepresentative m))

/-- The unchanged source preferred class is represented by this actual corrected boundary loop. -/
theorem sourcePreferredLongitude_pathClass (m : ℕ) :
    DoubleTwistCanonicalPeripheral.preferredLongitude m =
      FundamentalGroup.fromPath ⟦sourcePreferredLongitudeLoop m⟧ := rfl

/-- The canonical source meridian has the exact actual transported loop at the target point. -/
theorem sourceMeridian_transport_pathClass (m : ℕ) (hm : 2 ≤ m) :
    canonicalBasedGroupTransport m hm
        (complementMeridian (OrientedDoubleTwistEmbedding.actualRepresentative m)) =
      FundamentalGroup.fromPath
        ⟦transportSourceLoopAtTargetPoint m hm
          (complementMeridianLoop (OrientedDoubleTwistEmbedding.actualRepresentative m))⟧ :=
  canonicalBasedGroupTransport_pathClass m hm _

/-- Its inverse is exactly the inverse image class, with the same explicit basepoint path. -/
theorem sourceMeridian_inverse_transport (m : ℕ) (hm : 2 ≤ m) :
    canonicalBasedGroupTransport m hm
        (complementMeridian (OrientedDoubleTwistEmbedding.actualRepresentative m))⁻¹ =
      (FundamentalGroup.fromPath
        ⟦transportSourceLoopAtTargetPoint m hm
          (complementMeridianLoop (OrientedDoubleTwistEmbedding.actualRepresentative m))⟧)⁻¹ := by
  rw [canonicalBasedGroupTransport_inv, sourceMeridian_transport_pathClass]

/-- The canonical source preferred longitude has an actual ordinary loop image. -/
theorem sourcePreferredLongitude_transport_pathClass (m : ℕ) (hm : 2 ≤ m) :
    canonicalBasedGroupTransport m hm (DoubleTwistCanonicalPeripheral.preferredLongitude m) =
      FundamentalGroup.fromPath
        ⟦transportSourceLoopAtTargetPoint m hm (sourcePreferredLongitudeLoop m)⟧ :=
  canonicalBasedGroupTransport_pathClass m hm _

/-- Preserve the literal corrected peripheral word, including the actual source integer. -/
theorem sourcePreferredLongitude_transport_word (m : ℕ) (hm : 2 ≤ m) :
    canonicalBasedGroupTransport m hm (DoubleTwistCanonicalPeripheral.preferredLongitude m) =
      (canonicalBasedGroupTransport m hm
        (complementMeridian (OrientedDoubleTwistEmbedding.actualRepresentative m))) ^
          (-DoubleTwistCanonicalPeripheral.correctionInteger m) *
      canonicalBasedGroupTransport m hm
        (complementFramedLongitude (OrientedDoubleTwistEmbedding.actualRepresentative m)) := by
  change canonicalBasedGroupTransport m hm
    (KnotFramingCorrection.correctedComplementLongitude _ _) = _
  rw [KnotFramingCorrection.correctedComplementLongitude_eq, map_mul, map_zpow]

/-- Reflection negates the determinant of every actual ambient four-frame. -/
theorem mirror_rowFrame_det (x a b c : SphereChart.E4) :
    (KnotNormalOrientation.rowFrame
      (TwoTermRationalNumerator.ambientPlaneMirror x)
      (TwoTermRationalNumerator.ambientPlaneMirror a)
      (TwoTermRationalNumerator.ambientPlaneMirror b)
      (TwoTermRationalNumerator.ambientPlaneMirror c)).det =
      -(KnotNormalOrientation.rowFrame x a b c).det := by
  have hframe : KnotNormalOrientation.rowFrame
      (TwoTermRationalNumerator.ambientPlaneMirror x)
      (TwoTermRationalNumerator.ambientPlaneMirror a)
      (TwoTermRationalNumerator.ambientPlaneMirror b)
      (TwoTermRationalNumerator.ambientPlaneMirror c) =
      Matrix.of (fun i j : Fin 4 => (![1, 1, 1, -1] j : ℝ) *
        KnotNormalOrientation.rowFrame x a b c i j) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [KnotNormalOrientation.rowFrame, TwoTermRationalNumerator.ambientPlaneMirror_apply]
  rw [hframe, Matrix.det_mul_row]
  norm_num [Fin.prod_univ_succ]

/-- The actual source tube's positive meridian/longitude frame reflects to a negative frame. -/
theorem reflected_source_boundary_frame_det_neg (m : ℕ) (s z : Circle) :
    (KnotNormalOrientation.rowFrame
      (TwoTermRationalNumerator.ambientPlaneMirror
        (KnotBoundaryTorus.boundaryTorus (sourceEndpointRepresentative m) (s, z) : SphereChart.E4))
      (TwoTermRationalNumerator.ambientPlaneMirror
        (KnotTubeOrientation.boundaryRadialDerivative (sourceEndpointRepresentative m) s z))
      (TwoTermRationalNumerator.ambientPlaneMirror
        (KnotTubeOrientation.boundaryMeridianDerivative (sourceEndpointRepresentative m) s z))
      (TwoTermRationalNumerator.ambientPlaneMirror
        (KnotTubeOrientation.boundaryLongitudeDerivative (sourceEndpointRepresentative m) s z))).det < 0 := by
  rw [mirror_rowFrame_det]
  exact neg_neg_of_pos
    (KnotTubeOrientation.tubeBoundaryMeridianLongitude_det_pos (sourceEndpointRepresentative m) s z)

end KnotHolonomy.Handoff20261011.TargetPeripheralTransport
