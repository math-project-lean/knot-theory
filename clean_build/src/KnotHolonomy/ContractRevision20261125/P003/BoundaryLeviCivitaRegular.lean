import KnotHolonomy.ContractRevision20261125.P003.BoundaryRegularChristoffel
import KnotHolonomy.ContractRevision20261125.P003.BoundaryVectorFieldTransition
import KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaCoordinate

/-! Readback of the ORIGINAL Levi-Civita formula in any fixed retained
regular chart. The preferred chart in the original definition may vary;
its equality with this fixed-chart expression is proved by actual coordinate
covariance, including the positive Hessian term. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaRegular
open KnotHolonomy.Dots.SharedGeometry
open KnotHolonomy.Unknotting.KnotType KnotHolonomy.Family.KnotComplement
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open CovariantSobolev
open BoundaryI01Atlas BoundaryLeviCivitaOriginal BoundaryRegularChristoffel
open BoundaryVectorFieldCoordinates BoundaryVectorFieldTransition

universe u
variable {K : Representative} {d : ImmersedDisk K} {n : ℕ} {omega : ℝ}
abbrev E3 := BoundaryI01Atlas.E3

def boundaryMetric (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) : SmoothMetric (n := 3) (Complement (ASDGeometry.endKnot (K := K) side)) :=
  BoundaryOriginalMetric.originalMetric (ASDGeometry.endKnot (K := K) side)
    (Nat.cast_ne_zero.mpr hS.metric.1.ne')

def regularGamma (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (a : Complement (ASDGeometry.endKnot (K := K) side))
    (x : E3) : E3 →L[ℝ] E3 →L[ℝ] E3 :=
  BoundaryNativeChristoffel.christoffel (BoundaryActualAtlas.atlas S hS side)
    (BoundaryActualMetric.metric S hS side) (.inr a) x

theorem regularGamma_apply (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (a : Complement (ASDGeometry.endKnot (K := K) side))
    (x v w : E3) : regularGamma S hS side a x v w =
      originalChristoffelVector (boundaryMetric S hS side) a x v w :=
  christoffel_regular S hS side a x v w

theorem regularGamma_smooth (S : ASDSetup.Raw.{u} d n omega) (hS : S.GeometryConditions)
    (side : Bool) (a : Complement (ASDGeometry.endKnot (K := K) side)) :
    ContDiffOn ℝ ∞ (regularGamma S hS side a) (regularChart _ a).target :=
  BoundaryNativeChristoffel.christoffel_smooth (BoundaryActualAtlas.atlas S hS side)
    (BoundaryActualMetric.metric S hS side) (.inr a)

theorem leviCivita_fixed_chart (S : ASDSetup.Raw.{u} d n omega)
    (hS : S.GeometryConditions) (side : Bool)
    (a q : Complement (ASDGeometry.endKnot (K := K) side))
    (Y X : VectorField (n := 3) (M := Complement (ASDGeometry.endKnot (K := K) side)))
    (hq : q ∈ (regularChart _ a).source)
    (hY : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞ (fieldTotal _ Y) q) :
    chartVector a (leviCivitaFormula (boundaryMetric S hS side) Y X) (regularChart _ a q) =
      fderiv ℝ (chartVector a Y) (regularChart _ a q)
        (chartVector a X (regularChart _ a q)) +
      originalChristoffelVector (boundaryMetric S hS side) a (regularChart _ a q)
        (chartVector a X (regularChart _ a q)) (chartVector a Y (regularChart _ a q)) := by
  let R := ASDGeometry.endKnot (K := K) side
  let A := BoundaryActualAtlas.atlas S hS side
  let g := BoundaryActualMetric.metric S hS side
  let x : E3 := regularChart R q q
  let Phi : E3 → E3 := regularRegularPartial R q a
  have hq0 : q ∈ (regularChart R q).source := mem_chart_source E3 q
  have hx0 : x ∈ (regularChart R q).target := (regularChart R q).map_source hq0
  have hi : (regularChart R q).symm x = q := (regularChart R q).left_inv hq0
  have hx : x ∈ (regularRegularPartial R q a).source := by
    refine ⟨hx0,?_⟩
    change (regularChart R q).symm x ∈ (regularChart R a).source
    rw [hi]
    exact hq
  have he : Phi x = regularChart R a q := by
    change regularChart R a ((regularChart R q).symm x) = _
    rw [hi]
  have ha : x ∈ A.arrowDomain (.regular q a) := by
    refine ⟨⟨hx,hx0⟩,?_⟩
    change Phi x ∈ (regularChart R a).target
    rw [he]
    exact (regularChart R a).map_source hq
  have hPhi : ContDiffAt ℝ 2 Phi x :=
    (((regularRegularPartial R q a).contMDiffOn_toFun.contMDiffAt
      ((regularRegularPartial R q a).open_source.mem_nhds hx)).contDiffAt).of_le (by simp)
  have hYs : DifferentiableAt ℝ (chartVector q Y) x := by
    apply (chartVector_contDiffAt R q Y x hx0 ?_).differentiableAt (by simp)
    rw [hi]
    exact hY
  have hYt : DifferentiableAt ℝ (chartVector a Y) (Phi x) := by
    rw [he]
    apply (chartVector_contDiffAt R a Y _ ((regularChart R a).map_source hq) ?_).differentiableAt
      (by simp)
    have hi' : (regularChart R a).symm (regularChart R a q) = q :=
      (regularChart R a).left_inv hq
    rw [hi']
    exact hY
  have hGamma (v w : E3) :
      fderiv ℝ Phi x (regularGamma S hS side q x v w) =
        fderiv ℝ (fderiv ℝ Phi) x v w +
          regularGamma S hS side a (Phi x)
            (fderiv ℝ Phi x v) (fderiv ℝ Phi x w) :=
    BoundaryNativeChristoffelCovariance.christoffel_arrow A g (.regular q a) x ha v w
  have ht := BoundaryLeviCivitaCoordinate.covariant_vector_transform Phi
    (chartVector q Y) (chartVector a Y) x
    (regularGamma S hS side q x)
    (regularGamma S hS side a (Phi x))
    hPhi hYs hYt (chartVector_transition_eventually R q a Y x hx) hGamma
    (preferredTangentCoordinates q (X q))
  rw [regularGamma_apply,regularGamma_apply] at ht
  change fderiv ℝ Phi x
      (fderiv ℝ (chartVector q Y) x (preferredTangentCoordinates q (X q)) +
        originalChristoffelVector (boundaryMetric S hS side) q x
          (preferredTangentCoordinates q (X q)) (chartVector q Y x)) = _ at ht
  have hy : chartVector q Y x = preferredTangentCoordinates q (Y q) := chartVector_self q Y
  have hlc : preferredTangentCoordinates q (leviCivitaFormula (boundaryMetric S hS side) Y X q) =
      fderiv ℝ (chartVector q Y) x (preferredTangentCoordinates q (X q)) +
        originalChristoffelVector (boundaryMetric S hS side) q x
          (preferredTangentCoordinates q (X q)) (preferredTangentCoordinates q (Y q)) :=
    leviCivitaFormula_readback (boundaryMetric S hS side) Y X q
  rw [hy,← hlc] at ht
  have hX := chartVector_transition R q a X x hx
  have hL := chartVector_transition R q a
    (leviCivitaFormula (boundaryMetric S hS side) Y X) x hx
  have hXs : chartVector q X x = preferredTangentCoordinates q (X q) := chartVector_self q X
  have hLs : chartVector q (leviCivitaFormula (boundaryMetric S hS side) Y X) x =
      preferredTangentCoordinates q (leviCivitaFormula (boundaryMetric S hS side) Y X q) :=
    chartVector_self q (leviCivitaFormula (boundaryMetric S hS side) Y X)
  rw [hXs] at hX
  rw [hLs] at hL
  change chartVector a X (Phi x) = fderiv ℝ Phi x (preferredTangentCoordinates q (X q)) at hX
  change chartVector a (leviCivitaFormula (boundaryMetric S hS side) Y X) (Phi x) =
    fderiv ℝ Phi x
      (preferredTangentCoordinates q (leviCivitaFormula (boundaryMetric S hS side) Y X q)) at hL
  rw [← hX,← hL,he] at ht
  exact ht

#print axioms leviCivita_fixed_chart

end KnotHolonomy.ContractRevision20261125.P003.BoundaryLeviCivitaRegular
