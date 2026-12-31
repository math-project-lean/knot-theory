import KnotHolonomy.ProofExecution20261018.Task0302BowlConnector

/-! Remove the one original common stem by a free circle-map homotopy.
The based paths have different basepoints; their circle maps are homotopic.
The actual carrier, original physical band cores, Fin.rev order, and actual
Gauss factory are unchanged. No numerical Gauss value is asserted. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Function Topology
open scoped Topology
namespace KnotHolonomy.ProofExecution20261018.Task0302.StemRemoval
open KnotHolonomy.Handoff20261011
open TargetLinkingGaussMap TargetSeifertPairing
open IntegralSingularLoopClass IntegralTorusGaussCycle
open KnotHolonomy.Geometry KnotHolonomy.Family
open SeifertPositiveSurfaceSpine DoubleTwistSeifertPositiveBandSurface
open BowlConnector

section FreeLoopFamily
variable {X : Type*} [TopologicalSpace X]

/-- Transpose the two clocks. The common endpoint is a function of the homotopy
clock, so this path is closed in the function space even as its base moves. -/
private def transposeClosedLoopFamily (F : C(unitInterval × unitInterval, X))
    (hclosed : ∀ t : unitInterval, F (t, 0) = F (t, 1)) :
    Path
      (⟨fun t => F (t, 0), F.continuous.comp (by fun_prop)⟩ : C(unitInterval, X))
      (⟨fun t => F (t, 0), F.continuous.comp (by fun_prop)⟩ : C(unitInterval, X)) where
  toContinuousMap := (F.comp ContinuousMap.prodSwap).curry
  source' := by
    apply ContinuousMap.ext
    intro t
    rfl
  target' := by
    apply ContinuousMap.ext
    intro t
    exact (hclosed t).symm

/-- Descend a continuous family of closed paths whose basepoints may move,
using the unchanged original period-one quotient clock. -/
def closedLoopFamilyHomotopy {a b : X} (γ : Path a a) (δ : Path b b)
    (F : C(unitInterval × unitInterval, X))
    (hzero : ∀ s : unitInterval, F (0, s) = γ s)
    (hone : ∀ s : unitInterval, F (1, s) = δ s)
    (hclosed : ∀ t : unitInterval, F (t, 0) = F (t, 1)) :
    (closedLoopMap γ).Homotopy (closedLoopMap δ) where
  toContinuousMap :=
    (closedLoopMap (transposeClosedLoopFamily F hclosed)).uncurry.comp
      ContinuousMap.prodSwap
  map_zero_left s := by
    obtain ⟨r, rfl⟩ := unitInterval_coe_surjective s
    change closedLoopMap (transposeClosedLoopFamily F hclosed)
      ((r : ℝ) : LoopCircle) 0 = closedLoopMap γ ((r : ℝ) : LoopCircle)
    rw [closedLoopMap_apply, closedLoopMap_apply]
    exact hzero r
  map_one_left s := by
    obtain ⟨r, rfl⟩ := unitInterval_coe_surjective s
    change closedLoopMap (transposeClosedLoopFamily F hclosed)
      ((r : ℝ) : LoopCircle) 1 = closedLoopMap δ ((r : ℝ) : LoopCircle)
    rw [closedLoopMap_apply, closedLoopMap_apply]
    exact hone r

private def stemTail {a b : X} (σ : Path a b) (t : unitInterval) : Path (σ t) b :=
  (σ.truncateOfLE (t₀ := (t : ℝ)) (t₁ := (1 : ℝ)) t.property.2).cast
    (σ.extend_extends' t).symm σ.extend_one.symm

private theorem stemTail_continuous {a b : X} (σ : Path a b) :
    Continuous (fun z : unitInterval × unitInterval => stemTail σ z.1 z.2) := by
  change Continuous (fun z : unitInterval × unitInterval =>
    σ.truncate (z.1 : ℝ) 1 z.2)
  exact σ.truncate_continuous_family.comp
    (show Continuous (fun z : unitInterval × unitInterval =>
      ((z.1 : ℝ), (1 : ℝ), z.2)) by fun_prop)

private theorem stemTail_zero {a b : X} (σ : Path a b) :
    stemTail σ 0 = σ.cast σ.source rfl := by
  apply Path.ext
  funext s
  change (σ.truncate 0 1) s = σ s
  rw [σ.truncate_zero_one]
  rfl

private theorem stemTail_one {a b : X} (σ : Path a b) :
    stemTail σ 1 = (Path.refl b).cast σ.target rfl := by
  apply Path.ext
  funext s
  change (σ.truncate 1 1) s = b
  rw [σ.truncate_one_one]
  rfl

private def shrinkingConjugateFamily {a b : X} (σ : Path a b) (δ : Path b b) :
    C(unitInterval × unitInterval, X) where
  toFun z := ((stemTail σ z.1).trans (δ.trans (stemTail σ z.1).symm)) z.2
  continuous_toFun := by
    have htail := stemTail_continuous σ
    have hreverse := Path.symm_continuous_family (stemTail σ) htail
    have hδ : Continuous (fun z : unitInterval × unitInterval => δ z.2) :=
      δ.continuous.comp continuous_snd
    have hinner := Path.trans_continuous_family (fun _ : unitInterval => δ) hδ
      (fun t => (stemTail σ t).symm) hreverse
    exact Path.trans_continuous_family (stemTail σ) htail
      (fun t => δ.trans (stemTail σ t).symm) hinner

/-- Slide the basepoint along the given stem, then remove the two constant
pauses. This is a free circle-map homotopy, not a based path homotopy. -/
def conjugateClosedLoopHomotopy {a b : X} (σ : Path a b) (δ : Path b b) :
    (closedLoopMap (σ.trans (δ.trans σ.symm))).Homotopy (closedLoopMap δ) := by
  let padded : Path b b := (Path.refl b).trans (δ.trans (Path.refl b))
  have hzero : ∀ s : unitInterval,
      shrinkingConjugateFamily σ δ (0, s) = (σ.trans (δ.trans σ.symm)) s := by
    intro s
    change ((stemTail σ 0).trans (δ.trans (stemTail σ 0).symm)) s = _
    rw [stemTail_zero]
    rfl
  have hone : ∀ s : unitInterval,
      shrinkingConjugateFamily σ δ (1, s) = padded s := by
    intro s
    change ((stemTail σ 1).trans (δ.trans (stemTail σ 1).symm)) s = _
    rw [stemTail_one]
    rfl
  have hclosed : ∀ t : unitInterval,
      shrinkingConjugateFamily σ δ (t, 0) = shrinkingConjugateFamily σ δ (t, 1) := by
    intro t
    change ((stemTail σ t).trans (δ.trans (stemTail σ t).symm)) 0 =
      ((stemTail σ t).trans (δ.trans (stemTail σ t).symm)) 1
    simp only [Path.source, Path.target]
  exact (closedLoopFamilyHomotopy (σ.trans (δ.trans σ.symm)) padded
    (shrinkingConjugateFamily σ δ) hzero hone hclosed).trans
      (closedLoopMapHomotopy
        ((Path.Homotopy.reflTrans (δ.trans (Path.refl b))).trans
          (Path.Homotopy.transRefl δ)))
end FreeLoopFamily

variable (m : ℕ) (hm : 0 < m)

/-- The explicit boundary/band loop based at the actual attachment (0,0),
with no chosen stem. Its band segment is the unchanged physicalCorePath. -/
def boundaryCoreLoop (p : Fin 2) :
    Path (bowlInclusion m hm (bowlAttachment m hm 0 0 zeroWidth))
      (bowlInclusion m hm (bowlAttachment m hm 0 0 zeroWidth)) :=
  ((boundaryArc m hm 0 0 p 0).map (bowlInclusion m hm).continuous).trans
    ((physicalCorePath m hm p).trans
      ((boundaryArc m hm p 1 0 0).map (bowlInclusion m hm).continuous))

private def explicitCoreLoop_conjugateHomotopy (p : Fin 2) :
    Path.Homotopy (explicitCoreLoop m hm p)
      ((startConnector m hm 0).trans
        ((boundaryCoreLoop m hm p).trans (startConnector m hm 0).symm)) := by
  let σ := startConnector m hm 0
  let A := (boundaryArc m hm 0 0 p 0).map (bowlInclusion m hm).continuous
  let C := physicalCorePath m hm p
  let B := (boundaryArc m hm p 1 0 0).map (bowlInclusion m hm).continuous
  exact (Path.Homotopy.transAssoc σ A (C.trans (B.trans σ.symm))).trans
    ((Path.Homotopy.refl σ).hcomp
      (((Path.Homotopy.refl A).hcomp (Path.Homotopy.transAssoc C B σ.symm).symm).trans
        (Path.Homotopy.transAssoc A (C.trans B) σ.symm).symm))

/-- Remove the actual common stem after the required genuine path
reassociations, allowing the circle-map basepoint to move. -/
def explicitCoreLoop_closedLoopHomotopy (p : Fin 2) :
    (closedLoopMap (explicitCoreLoop m hm p)).Homotopy
      (closedLoopMap (boundaryCoreLoop m hm p)) :=
  (closedLoopMapHomotopy (explicitCoreLoop_conjugateHomotopy m hm p)).trans
    (conjugateClosedLoopHomotopy (startConnector m hm 0) (boundaryCoreLoop m hm p))

/-- The actual original carrier circle is freely homotopic to the explicit
boundary/band loop, retaining the original physical Fin.rev order. -/
def carrierCircle_boundaryCoreLoopHomotopy (i : Fin 2) :
    (carrierCircle m hm i).Homotopy
      (closedLoopMap (boundaryCoreLoop m hm (Fin.rev i))) :=
  (closedLoopMapHomotopy (carrierLoop_homotopic_explicitCoreLoop m hm i).some).trans
    (explicitCoreLoop_closedLoopHomotopy m hm (Fin.rev i))

/-- Consume the original actual Gauss class equality and the two new free
homotopies. Normal, raw -epsilon, pushed/base clocks and B-minus-A stay fixed. -/
theorem actualGaussClass_eq_boundaryCoreLoops (ε : ℝ)
    (hε : ε ∈ Ioo 0 (TargetPushOffSeparation.separationWidth m hm)) (i j : Fin 2) :
    actualGauss2ClassZ m hm i j =
      mappedTorus2ClassZ (carrierLoopGaussMap m hm ε hε
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev i)))
        (closedLoopMap (boundaryCoreLoop m hm (Fin.rev j)))) :=
  (actualGaussClass_eq_explicitCoreLoops m hm ε hε i j).trans
    (carrierLoopGaussClass_eq_of_homotopy m hm ε hε
      (explicitCoreLoop_closedLoopHomotopy m hm (Fin.rev i))
      (explicitCoreLoop_closedLoopHomotopy m hm (Fin.rev j)))

#check closedLoopFamilyHomotopy
#check conjugateClosedLoopHomotopy
#check boundaryCoreLoop
#check explicitCoreLoop_closedLoopHomotopy
#check carrierCircle_boundaryCoreLoopHomotopy
#check actualGaussClass_eq_boundaryCoreLoops
#print axioms closedLoopFamilyHomotopy
#print axioms conjugateClosedLoopHomotopy
#print axioms boundaryCoreLoop
#print axioms explicitCoreLoop_closedLoopHomotopy
#print axioms carrierCircle_boundaryCoreLoopHomotopy
#print axioms actualGaussClass_eq_boundaryCoreLoops
#print conjugateClosedLoopHomotopy
#print explicitCoreLoop_closedLoopHomotopy
#print actualGaussClass_eq_boundaryCoreLoops
end KnotHolonomy.ProofExecution20261018.Task0302.StemRemoval
