import CT04ActualShellPointDetector
noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
open Set Topology Function CategoryTheory Manifold AlgebraicTopology DifferentialGeometry.Topology
open scoped Manifold ContDiff unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualInnerChartSphere
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.FullContracts20261013 FloerObjects Completion ExceptionalPairing
open KnotHolonomy.ContractRevision20261109 KnotHolonomy.ContractRevision20261110
open SourceEndpointContracts SourceActualCapAttachment SourceActualTwoCapGluing001
open SourceActualIncomingAttachment001 SourceOpenCollarGluing SourceTruncatedCollarGluing
open GP031045V2 GP031047 GP031048 GP031049 GP031050 GP031053 GP031055 GP031058
open CT01CurrentActualAmbientOpenCover CT01CurrentAmbientRetainedOpenSDR
open CT01OutgoingSameSeamSupportedChain CT01OutgoingCutSignedClosure
open CT01ActualIntegralWToClosedH2 CT09ActualPositiveCapEndpoint
open CategoryTheory.Limits
attribute [local instance] quotientTopology

open CT09SamePrismNaturality
open CT09ActualCapResidualBounds CT01LiteralRetainedW
open CT09SignedActualResidualPrism CT09ActualThetaClip CT09RetainedCappingBoundary
open CT09ActualPositiveCapEndpoint CT09ActualSignedSeamReadback CT09ActualBoundaryCancel
open CT09ExactHsCoreReadback CT01OriginalRetainedSignedSuppliers CT01OriginalRetainedCylinderRestriction
open CT01OriginalClockPrismLocalization CT01OriginalIncomingExactSeamFill
open EndpointIndexContracts

open CT09ActualPrismAbsoluteChain CT04ActualPositiveCapFilling
open CT01ActualOutgoingAbsCoordinate CT01LiteralIntegralRationalAbsolute
open KnotHolonomy.ContractRevision20261026 NativeActualOriginalSourceFundamentalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczTorusLocalCycle
open KnotHolonomy.Handoff20261011.IntegralHurewiczCircle

open CT04OriginalSignedCubeCallsite
open KnotHolonomy.Geometry.SurfaceLocalGeometry

open KnotHolonomy.ContractRevision20261029.ActualAmbientCoreTopology
open KnotHolonomy.ContractRevision20261020.PositiveWeightSupply
open CT01CurrentFixedClockSeamHomeomorph
open _root_.Topology



section Germ
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B] [T1Space A] [T1Space B]

/-- Same actual chart relative map computed on any true open germ in its
source, not a forced global extension of its formula off that source. -/
theorem relative_map_of_chart_germ (n : ℕ) (e : OpenPartialHomeomorph A B)
    (f : C(A,B)) (p : A) (hp : p ∈ e.source)
    (S : Set A) (ho : IsOpen S) (hS : p ∈ S) (hs : S ⊆ e.source)
    (h : EqOn e f S)
    (hf : MapsTo f ({p}:Set A)ᶜ ({e p}:Set B)ᶜ) :
    (integralLocalHomologyOpenPartialHomeomorphIso n e p hp).hom.hom =
      integralRelativeHomologyMap n f hf := by
  let i : C(S,A) := singularSubspaceInclusion S
  let g : C(S,B) := ⟨fun x => e x,(e.continuousOn.mono hs).domRestrict⟩
  have agree : g = f.comp i := ContinuousMap.ext (fun q => h q.property)
  let E := integralLocalHomologyNeighborhoodIso n p S ho hS
  have read := integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood n e p S ho hS hs
  have comp := integralRelativeHomologyMap_comp n i f
    (neighborhoodPointComplement_mapsTo p S hS) hf
  apply LinearMap.ext
  intro z
  obtain ⟨w,hw⟩ := E.toLinearEquiv.surjective z
  change E.hom.hom w = z at hw
  rw [←hw]
  refine (DFunLike.congr_fun read w).trans ?_
  have transport {u v : C(S,B)} (hu : MapsTo u ({(⟨p,hS⟩ : S)}:Set S)ᶜ ({e p}:Set B)ᶜ)
      (hv : MapsTo v ({(⟨p,hS⟩ : S)}:Set S)ᶜ ({e p}:Set B)ᶜ)
      (eq : u = v) :
      integralRelativeHomologyMap n u hu w = integralRelativeHomologyMap n v hv w := by
    subst v
    rfl
  exact (transport _ _ agree).trans (DFunLike.congr_fun comp w)
end Germ

section Chart
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
open Metric
local notation "ZP" => ({(0:E)}:Set E)ᶜ

private def literalRadialClamp (r : ℝ) (hr : 0 < r) : C(E,E) :=
  ⟨fun z => (r / max r ‖z‖) • z,
    (continuous_const.div (continuous_const.max continuous_norm)
      (fun z => (hr.trans_le (le_max_left r ‖z‖)).ne')).smul continuous_id⟩

private theorem clamp_in_ball (r : ℝ) (hr : 0 < r) (z : E) :
    literalRadialClamp r hr z ∈ closedBall (0:E) r := by
  change (r / max r ‖z‖) • z ∈ closedBall (0:E) r
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg hr.le ((hr.trans_le (le_max_left r ‖z‖)).le))]
  rw [div_mul_eq_mul_div,div_le_iff₀ (hr.trans_le (le_max_left r ‖z‖))]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

private theorem clamp_eq_on_ball (r : ℝ) (hr : 0 < r) {z : E}
    (hz : z ∈ closedBall (0 : E) r) : literalRadialClamp r hr z = z := by
  change (r / max r ‖z‖) • z = z
  rw [mem_closedBall,dist_zero_right] at hz
  rw [max_eq_left hz,div_self hr.ne',one_smul]

private theorem clamp_avoids_zero (r : ℝ) (hr : 0 < r) {z : E} (hz : z ≠ 0) :
    literalRadialClamp r hr z ≠ 0 := by
  change (r / max r ‖z‖) • z ≠ 0
  exact smul_ne_zero (div_pos hr (hr.trans_le (le_max_left r ‖z‖))).ne' hz

/-- Continuous extension of the actual given chart on its fixed closed
radial ball. It is a proof device into the same original Euclidean puncture. -/
def literalClampedChart (e : OpenPartialHomeomorph E E) (r : ℝ) (hr : 0<r)
    (he : closedBall (0:E) r ⊆ e.source) : C(E,E) :=
  ⟨fun z => e (literalRadialClamp r hr z),
    continuousOn_univ.mp <|
      e.continuousOn.comp (literalRadialClamp r hr).continuous.continuousOn
        (fun z _ => he (clamp_in_ball r hr z))⟩

theorem literalClampedChart_agrees (e : OpenPartialHomeomorph E E) (r : ℝ) (hr : 0<r)
    (he : closedBall (0:E) r ⊆ e.source) {z : E}
    (hz : z ∈ closedBall (0:E) r) : literalClampedChart e r hr he z = e z :=
  congrArg e (clamp_eq_on_ball r hr hz)

theorem literalClampedChart_maps_puncture (e : OpenPartialHomeomorph E E)
    (r : ℝ) (hr : 0<r) (he : closedBall (0:E) r ⊆ e.source) :
    MapsTo (literalClampedChart e r hr he) ZP ({e 0}:Set E)ᶜ := by
  intro z hz hh
  change z ≠ 0 at hz
  change e (literalRadialClamp r hr z) = e 0 at hh
  exact clamp_avoids_zero r hr hz
    (e.injOn (he (clamp_in_ball r hr z)) (he (mem_closedBall_self hr.le)) hh)

/-- H3 of the literal chart covering the removed center is injective on
the punctured Euclidean map, by the exact point-pair H4 and natural LES.
No auxiliary orientation or positive four-cube is involved. -/
theorem clamped_chart_puncture_h3_injective (e : OpenPartialHomeomorph E E)
    (r : ℝ) (hr : 0<r) (he : closedBall (0:E) r ⊆ e.source) :
    Injective (integralSingularHomologyMap 3 (singularPairRestriction
      (literalClampedChart e r hr he) (literalClampedChart_maps_puncture e r hr he))) := by
  let f := literalClampedChart e r hr he
  let hf := literalClampedChart_maps_puncture e r hr he
  let T : Set E := ({e 0}:Set E)ᶜ
  have e0 : (0:E) ∈ e.source := he (mem_closedBall_self hr.le)
  have hgerm : (integralLocalHomologyOpenPartialHomeomorphIso 4 e 0 e0).hom.hom =
      integralRelativeHomologyMap 4 f hf :=
    relative_map_of_chart_germ 4 e f 0 e0 (ball 0 r) isOpen_ball (mem_ball_self hr)
      (ball_subset_closedBall.trans he) (fun z hz => (literalClampedChart_agrees e r hr he
        (ball_subset_closedBall hz)).symm) hf
  have hi : Injective (integralRelativeHomologyMap 4 f hf) :=
    hgerm ▸ (integralLocalHomologyOpenPartialHomeomorphIso 4 e 0 e0).toLinearEquiv.injective
  let es := integralRelativeConnectingEquivOfContractible 3 (by decide) (ZP : Set E)
  let et := integralRelativeConnectingEquivOfContractible 3 (by decide) T
  have natural := integralRelativeConnecting_natural 3 f hf
  intro a b ab
  obtain ⟨x,hx⟩ := es.surjective a
  obtain ⟨y,hy⟩ := es.surjective b
  change integralRelativeConnecting 3 (ZP : Set E) x = a at hx
  change integralRelativeConnecting 3 (ZP : Set E) y = b at hy
  have ab' : integralRelativeConnecting 3 T (integralRelativeHomologyMap 4 f hf x) =
      integralRelativeConnecting 3 T (integralRelativeHomologyMap 4 f hf y) := by
    calc
      _ = integralSingularHomologyMap 3 (singularPairRestriction f hf)
          (integralRelativeConnecting 3 (ZP : Set E) x) := (DFunLike.congr_fun natural x).symm
      _ = integralSingularHomologyMap 3 (singularPairRestriction f hf)
          (integralRelativeConnecting 3 (ZP : Set E) y) := by rw [hx,hy]; exact ab
      _ = _ := DFunLike.congr_fun natural y
  have xy := hi (et.injective ab')
  exact hx.symm.trans (xy ▸ hy)

/-- Literal radius-r sphere in the coordinate puncture, parametrized by
the genuine unit sphere with no extra orientation correction. -/
def literalRadiusSphereIntoPuncture (r : ℝ) (hr : 0<r) :
    C(↥(sphere (0:E) 1),↥(ZP : Set E)) := by
  let g : C(↥(sphere (0:E) 1),E) := ⟨fun s => r • s.val,continuous_const.smul continuous_subtype_val⟩
  have hn (s : ↥(sphere (0:E) 1)) : ‖s.val‖=1 := by
    have p := s.property
    rwa [mem_sphere,dist_zero_right] at p
  have hz (s : ↥(sphere (0:E) 1)) : g s ∈ ZP := by
    change r • s.val ≠ 0
    exact smul_ne_zero hr.ne' (fun h => by simpa [h] using hn s)
  exact ⟨fun s => ⟨g s,hz s⟩,g.continuous.subtype_mk hz⟩

private def literalDirectionFromPuncture : C(↥(ZP : Set E),↥(sphere (0:E) 1)) := by
  have hn (p : ↥(ZP : Set E)) : ‖p.val‖ ≠ 0 := norm_ne_zero_iff.mpr p.property
  let h : C(↥(ZP : Set E),E) := ⟨fun p => ‖p.val‖⁻¹ • p.val,
    (((continuous_norm.comp continuous_subtype_val).inv₀ hn).smul continuous_subtype_val)⟩
  have hv (p : ↥(ZP : Set E)) : h p ∈ sphere (0:E) 1 := by
    change ‖p.val‖⁻¹ • p.val ∈ sphere (0:E) 1
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (hn p)]
  exact ⟨fun p => ⟨h p,hv p⟩,h.continuous.subtype_mk hv⟩

private theorem sphere_puncture_left_inverse (r : ℝ) (hr : 0<r) :
    (literalDirectionFromPuncture (E:=E)).comp (literalRadiusSphereIntoPuncture r hr) =
      ContinuousMap.id _ := by
  apply ContinuousMap.ext
  intro s
  apply Subtype.ext
  have hu : ‖s.val‖ = 1 := by
    have h := s.property
    rwa [mem_sphere,dist_zero_right] at h
  change ‖r • s.val‖⁻¹ • (r • s.val) = s.val
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one,smul_smul,
    inv_mul_cancel₀ hr.ne',one_smul]

/-- The literal sphere in the original puncture chart injects on integral
H3 into the physical Euclidean space punctured at exactly the removed
chart center. The supplied e and r are unchanged and its value on the
sphere is exactly e (r • θ). -/
theorem literal_chart_unit_sphere_h3_injective (e : OpenPartialHomeomorph E E)
    (r : ℝ) (hr : 0<r) (he : closedBall (0:E) r ⊆ e.source) :
    ∃ (s : C(↥(sphere (0:E) 1),↥(({e 0}:Set E)ᶜ))),
      (∀ θ,(s θ).val = e (r • θ.val)) ∧
      Injective (integralSingularHomologyMap 3 s) := by
  let c := literalRadiusSphereIntoPuncture (E:=E) r hr
  let d := literalDirectionFromPuncture (E:=E)
  let f := literalClampedChart e r hr he
  let hf := literalClampedChart_maps_puncture e r hr he
  let s := (singularPairRestriction f hf).comp c
  have inv := sphere_puncture_left_inverse (E:=E) r hr
  have hi : Injective (integralSingularHomologyMap 3 c) := by
    have comp := integralSingularHomologyMap_comp 3 c d
    rw [inv,integralSingularHomologyMap_id] at comp
    intro x y xy
    exact (DFunLike.congr_fun comp x).trans
      ((congrArg (integralSingularHomologyMap 3 d) xy).trans (DFunLike.congr_fun comp y).symm)
  refine ⟨s,?_,?_⟩
  · intro θ
    have hu : ‖θ.val‖ = 1 := by
      have h := θ.property
      rwa [mem_sphere,dist_zero_right] at h
    change f (r • θ.val) = e (r • θ.val)
    apply literalClampedChart_agrees e r hr he
    rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hu,mul_one]
  · rw [integralSingularHomologyMap_comp]
    exact (clamped_chart_puncture_h3_injective e r hr he).comp hi
end Chart

#print axioms clamped_chart_puncture_h3_injective
#print axioms literal_chart_unit_sphere_h3_injective
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT04ActualInnerChartSphere
