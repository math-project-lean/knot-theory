import CT01ActualAffineChart
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffineChartRelative
section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]

/-- The true global pointed-pair map reads as the chart-induced map if the
global map agrees on the actual open chart. This is exact, not merely
an abstract equality between two class dimensions. -/
theorem relativeChartMap_eq_global (n : ℕ) (e : OpenPartialHomeomorph X Y)
    (f : C(X,Y)) (p : X) (hp : p ∈ e.source) (h : EqOn e f e.source)
    (hf : MapsTo f ({p}:Set X)ᶜ ({e p}:Set Y)ᶜ) :
    (integralLocalHomologyOpenPartialHomeomorphIso n e p hp).hom.hom =
      integralRelativeHomologyMap n f hf := by
  let W := e.source
  let i : C(W,X) := singularSubspaceInclusion W
  let g : C(W,Y) := ⟨fun x => e x,e.continuousOn.domRestrict⟩
  have agree : g = f.comp i := ContinuousMap.ext (fun q => h q.property)
  let M := integralLocalHomologyNeighborhoodIso n p W e.open_source hp
  have read := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n
    e p W e.open_source hp (subset_refl W)
  have comp := integralRelativeHomologyMap_comp n i f
    (neighborhoodPointComplement_mapsTo p W hp) hf
  apply LinearMap.ext
  intro z
  obtain ⟨w,hw⟩ := M.toLinearEquiv.surjective z
  change M.hom.hom w = z at hw
  rw [←hw]
  refine (DFunLike.congr_fun read w).trans ?_
  have transport {u v : C(W,Y)} (hu : MapsTo u ({(⟨p,hp⟩ : W)}:Set W)ᶜ ({e p}:Set Y)ᶜ)
      (hv : MapsTo v ({(⟨p,hp⟩ : W)}:Set W)ᶜ ({e p}:Set Y)ᶜ)
      (eq : u = v) :
      integralRelativeHomologyMap n u hu w = integralRelativeHomologyMap n v hv w := by
    subst v
    rfl
  exact (transport _ _ agree).trans (DFunLike.congr_fun comp w)

omit [T1Space X] [T1Space Y] in
theorem centeredPointCast {a b : Y} (n : ℕ) (h : a = b) (g : C(X,Y)) {p : X}
    (hf : MapsTo g ({p}:Set X)ᶜ ({a}:Set Y)ᶜ)
    (hg : MapsTo g ({p}:Set X)ᶜ ({b}:Set Y)ᶜ) :
    (eqToHom (congrArg (integralLocalHomology n) h)).hom.comp
      (integralRelativeHomologyMap n g hf) = integralRelativeHomologyMap n g hg := by
  subst b
  ext z
  simp

end

open KnotHolonomy.FullContracts20261013 FloerObjects Completion
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001 SourceOpenCollarGluing GP031045V2 GP031050
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
attribute [local instance] quotientTopology
open CT01ActualAffineChart CT01ActualAffinePair CT01ActualSquarePlaneAffine
open CT01ActualOutgoingSquarePair CT01ActualOutgoingPointExcision CT01ActualOutgoingPointIso
open CT01NativeSquareRadial CT01NativeSquareBoundaryLift CT01ActualPlaneCubeMark
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (G : Geometry d.disk)
local notation "Y" => OriginalSigma x d G
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "Q" => unitInterval × unitInterval
local notation "T" => capAttachmentTimeOpen x d
local notation "p₀" => CT01NativeSquareRadial.center

/-- The actual normalized physical chart reads the strict posted relative square
as the literal original positive plane cube at the identical original q. -/
theorem actual_affine_chart_reads_same_q_cube
    (t : T) (η : ℝ) (hη : 0 < η) (hlt : η < t.val) :
    letI := GP031054.originalSigmaHausdorff x d G
    let f := exactNativeSquarePosting x d G t η hη hlt
    let e := originalOutgoingPointAffineChart x d G t η hη hlt
    let q := sameOutgoingPoint x d G t η hη hlt
    ∀ (he : q ∈ e.source) (hz : e q = (0:E))
      (hf : MapsTo f puncture ({q}:Set Y)ᶜ),
      (eqToHom (congrArg (integralLocalHomology 2) hz)).hom
        ((integralLocalHomologyOpenPartialHomeomorphIso 2 e q he).hom.hom
          (integralRelativeHomologyMap 2 f hf (squareRelative2ClassZ p₀ center_interior))) =
        literalPlaneTwo := by
  let := GP031054.originalSigmaHausdorff x d G
  let P := sameNativeSquareOpenPartialHomeomorph x d G t η hη hlt
  let f := exactNativeSquarePosting x d G t η hη hlt
  let e := originalOutgoingPointAffineChart x d G t η hη hlt
  have hp : p₀ ∈ P.source := center_in_exact_real_square_interior
  have read (b : P.source) : P b.val = f b.val :=
    actual_square_chart_same_posting x d G t η hη hlt b.val
  have peq : P p₀ = sameOutgoingPoint x d G t η hη hlt :=
    exact_native_square_posts_center x d G t η hη hlt
  dsimp only
  intro he hz hf
  generalize eq : sameOutgoingPoint x d G t η hη hlt = q at he hz hf ⊢
  have heq : P p₀ = q := peq.trans eq
  clear eq peq
  subst q
  let B := P.trans e
  have hb : p₀ ∈ B.source := ⟨hp,he⟩
  have hB : EqOn B planeSquareAffine B.source := by
    intro w hw
    change affineOpenPartialChart (P.symm (P w)) = planeSquareAffine w
    rw [P.left_inv hw.1]
    rfl
  have hfp : MapsTo planeSquareAffine puncture ({B p₀}:Set E)ᶜ :=
    hz.symm ▸ affineSquareMapsPuncture
  have h1 : (integralLocalHomologyOpenPartialHomeomorphIso 2 P p₀ hp).hom.hom =
      integralRelativeHomologyMap 2 f hf :=
    relativeChartMap_eq_global 2 P f p₀ hp (fun w hw => read ⟨w,hw⟩) hf
  have h2 : (integralLocalHomologyOpenPartialHomeomorphIso 2 B p₀ hb).hom.hom =
      integralRelativeHomologyMap 2 planeSquareAffine hfp :=
    relativeChartMap_eq_global 2 B planeSquareAffine p₀ hb hB hfp
  have hcomp := integralLocalHomologyOpenPartialHomeomorphIso_trans 2 P e p₀ hp he
  let a := squareRelative2ClassZ p₀ center_interior
  have hval := congrArg (fun u => u.hom.hom a) hcomp
  have hval' :
      (integralLocalHomologyOpenPartialHomeomorphIso 2 B p₀ hb).hom.hom a =
      (integralLocalHomologyOpenPartialHomeomorphIso 2 e (P p₀) he).hom.hom
        ((integralLocalHomologyOpenPartialHomeomorphIso 2 P p₀ hp).hom.hom a) := hval
  change (eqToHom (congrArg (integralLocalHomology 2) hz)).hom
    ((integralLocalHomologyOpenPartialHomeomorphIso 2 e (P p₀) he).hom.hom
      (integralRelativeHomologyMap 2 f hf a)) = _
  let C := (eqToHom (congrArg (integralLocalHomology 2) hz)).hom
  let N := (integralLocalHomologyOpenPartialHomeomorphIso 2 e (P p₀) he).hom.hom
  have step1 := congrArg (fun u => C (N u)) (DFunLike.congr_fun h1 a).symm
  have step2 := congrArg C hval'.symm
  have step3 := congrArg C (DFunLike.congr_fun h2 a)
  have step4 := DFunLike.congr_fun (centeredPointCast 2 hz planeSquareAffine hfp affineSquareMapsPuncture) a
  exact step1.trans (step2.trans (step3.trans (step4.trans affineSquare_localClass_eq_originalCube)))

#print axioms relativeChartMap_eq_global
#print axioms centeredPointCast
#print axioms actual_affine_chart_reads_same_q_cube
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01ActualAffineChartRelative
