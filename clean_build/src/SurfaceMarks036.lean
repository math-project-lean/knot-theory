import ChartProductDet036
import TwelvePrimal
import OutgoingRetainedBand
import TwinSquare
import OriginalPhysicalSquare
import SlidePoint036
import AbsolutePair036
import ChangeMark036
import SurfaceJoin036
import TwoLinear036
import SectionPath036
import PointSplit036
import TwoThom036
import ModelPairing036
import TwoLinearAction036
import ChartRay036
import BallAngles036
noncomputable section
open Set Function Filter Bundle Manifold CategoryTheory
open scoped Topology ContDiff Manifold unitInterval
namespace Knot036.Two
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open DG01 DG01.RationalCap P040SigmaModel P040DG11 P040DG11.Coefficient
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

open PD05 PD06 TE06
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
local notation "W₂" => EuclideanSpace ℝ (Fin 2)
local notation "W₄" => EuclideanSpace ℝ (Fin 4)

local instance (n : ℕ) : NormedAddCommGroup (PD04.V n) :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin n)))
local instance (n : ℕ) : NormedSpace ℝ (PD04.V n) :=
  inferInstanceAs (NormedSpace ℝ (EuclideanSpace ℝ (Fin n)))

variable {M : Type} [TopologicalSpace M] [ChartedSpace W₂ M]
variable [IsManifold 𝓘(ℝ,W₂) ∞ M] [T2Space M]

open DifferentialGeometry.Topology

theorem read_primitive {X E : Type} [TopologicalSpace X] [T2Space X]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (k : ℕ) (μ : integralLocalHomology k (0:E))
    (e : X → OpenPartialHomeomorph X E) (h : ∀ p, p ∈ (e p).source) (p : X) :
    primitivePointOrientation k μ e h p = chartPointClass k (e p) p (h p) μ := by rfl

theorem mark_two {X : Type} [TopologicalSpace X] [T2Space X]
    (e : X → OpenPartialHomeomorph X W₂) (h : ∀ p, p ∈ (e p).source) (p : X) :
    trueTwoPointOrientation e h p = chartPointClass 2 (e p) p (h p) PD04.literalPlaneTwo :=
  read_primitive 2 PD04.literalPlaneTwo e h p

theorem mark_four {X : Type} [TopologicalSpace X] [T2Space X]
    (e : X → OpenPartialHomeomorph X W₄) (h : ∀ p, p ∈ (e p).source) (p : X) :
    trueFourPointOrientation e h p = chartPointClass 4 (e p) p (h p) PD04.literalFourClass :=
  read_primitive (E:=W₄) 4 PD04.literalFourClass e h p

theorem equal_surface_marks (O O' : SmoothOrientation (n:=2) M) (p : M)
    (h : ∀ w, 0 < O.topForm p w ↔ 0 < O'.topForm p w) :
    trueTwoPointOrientation (surfacePointChart O) (surfacePointChart_source O) p =
    trueTwoPointOrientation (surfacePointChart O') (surfacePointChart_source O') p := by
  let A : W₂ ≃L[ℝ] W₂ := (surfacePointCorrection O p).symm.trans (surfacePointCorrection O' p)
  rw [mark_two,mark_two]
  k036_done change_mark (k:=2) (surfacePointChart O p) (surfacePointChart O' p) p
    (surfacePointChart_source O p) (surfacePointChart_source O' p) A (chart_ray_det O O' p h)
    (chart_ray_read O O' p) PD04.literalPlaneTwo

theorem equal_product_marks (O O' : SmoothOrientation (n:=2) M) (p : M × M)
    (h : ∀ q w, 0 < O.topForm q w ↔ 0 < O'.topForm q w) :
    let e : OpenPartialHomeomorph (M × M) W₄ := convertChartModel positiveProductCoordinates
      ((surfacePointChart O p.1).prod (surfacePointChart O p.2))
    let f : OpenPartialHomeomorph (M × M) W₄ :=
      originalProductChart (surfacePointChart O' p.1) (surfacePointChart O' p.2)
    ∀ (he : p ∈ e.source) (hf : p ∈ f.source), chartPointClass 4 e p he PD04.literalFourClass =
      chartPointClass 4 f p hf PD04.literalFourClass := by
  intro e f he hf
  let A (y : M) : W₂ ≃L[ℝ] W₂ :=
    (surfacePointCorrection O y).symm.trans (surfacePointCorrection O' y)
  let J : (W₂ × W₂) ≃L[ℝ] W₄ := positiveProductCoordinates
  let R : (W₂ × W₂) ≃L[ℝ] W₄ := originalBlockEquiv.symm
  have hr : R = J := by k036_done block_to_join
  let L := pair_transverse J (A p.1) (A p.2)
  have hL := pair_transverse_det J (A p.1) (A p.2)
    (chart_ray_det O O' p.1 (h _)) (chart_ray_det O O' p.2 (h _))
  have hm (q : M × M) : f q = L (e q) := by
    change R (surfacePointChart O' p.1 q.1,surfacePointChart O' p.2 q.2) =
      pair_transverse J (A p.1) (A p.2) (J (surfacePointChart O p.1 q.1,surfacePointChart O p.2 q.2))
    rw [hr,pair_transverse_read,chart_ray_read O O' p.1,chart_ray_read O O' p.2]
  exact change_mark (k:=4) e f p he hf L hL hm PD04.literalFourClass
#print axioms read_primitive
#print axioms mark_two
#print axioms mark_four
#print axioms equal_surface_marks
#print axioms equal_product_marks
end Knot036.Two
end
