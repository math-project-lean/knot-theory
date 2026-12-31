import KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalTube
import KnotHolonomy.ProofExecution20261021.Task0304CircleEquivariantAveraging
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Instances.ZMultiples
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.InnerProductSpace.Orientation
import Mathlib.Tactic

/-!
SOURCE ONLY: complete candidate proof scripts, not elaborated/native/printer.
One actual M372 selection is retained, including its original cSigma/A/mu/F,
intrinsic orientation/action, sign-corrected SAME muG/G, and SAME tube H.
The tube conjunct is scoped inside the existing muG/G existential so that the
new orbit-period conclusion refers to these exact simultaneous witnesses.

The radial complement map is constructed jointly on (0,epsilonTube) x unitN
from its literal physical formula and actual tube offzero avoidance. No
parameter continuity is inferred from separate existential radius maps.
A positive small intrinsic M353 circle is transported by one joint cylinder
homotopy varying radius and phase. Every intermediate circle avoids ENTIRE K.
The loop basepoint may move: an arbitrary final real lift is lifted backwards,
and its real endpoint difference is constant because its quotient is zero.

No degree/class/framing/tube provider is added as an original theorem premise.
No c or P is replaced. The SAME actual hDegree is passed to M376 for the SAME
f=G.comp E and SAME real action rho. The resulting continuous Q/g preserve
that f by a real correction and give actual equivariance. This supplies no
framing, exactpolar/coherentgerm, W/unitball/Gauss/core or03.06.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
universe u
open Set Function CategoryTheory AlgebraicTopology unitInterval Module InnerProductSpace
open scoped Manifold ContDiff _root_.Topology InnerProductSpace RealInnerProductSpace

namespace KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalOrbitDegree

open KnotHolonomy.Unknotting
open KnotHolonomy.Geometry
open SurfaceLocalGeometry
open KnotHolonomy.Handoff20261011.ClassicalGenusComparison
open KnotHolonomy.Handoff20261011.TargetConvention
open KnotHolonomy.Handoff20261011.IntegralSingularLoopClass
open Task0304BallSafeDependentPacket
open Task0304BallSafeNormalTransitions
open Task0304ActualGeometricPathAvoidance
open Task0304ActualLocalMeridianFunctional
open Task0304ActualProductBallMeridianIso
open Task0304ActualWholeOverlapRelativeAgreement
open Task0304ActualGlobalMeridianFunctional
open Task0304ActualGlobalMeridianMonodromy
open Task0304ActualConvexMeridianCocycle
open Task0304ActualCechPartitionCircle
open Task0304ActualCircleCharacterRealization
open Task0304ActualPacketCircleMeridianMap
open Task0304ActualSameCirclePatchLog
open Task0304ActualCutoffCircleHomotopy
open Task0304ActualPacketNormalPlanes
open Task0304ActualNormalTotalSpace
open KnotHolonomy.Topology.CircleFundamentalGroup
open KnotHolonomy.Topology.ComplexLinearLocalWinding
open KnotHolonomy.Handoff20261011.IntegralHurewiczBackward
open KnotHolonomy.Handoff20261011.IntegralHurewiczEquiv
open Task0304BallSafePositiveNormalCircle
open KnotHolonomy.Topology.FourPuncturedPlaneSinglePoint
open KnotHolonomy.Unknotting.SphereChart

private def circleParameter (t : ℝ) : Circle :=
  AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
    (t : AddCircle (1 : ℝ))

private theorem circleParameter_exp (t : ℝ) :
    circleParameter t = Circle.exp (2 * Real.pi * t) := by
  simp only [circleParameter, AddCircle.homeomorphCircle_apply,
    AddCircle.toCircle_apply_mk, div_one]

private theorem continuous_circleParameter : Continuous circleParameter := by
  change Continuous (fun t : ℝ =>
    AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
      (t : AddCircle (1 : ℝ)))
  exact (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).continuous.comp
    (AddCircle.continuous_mk' (1 : ℝ))

private theorem circleParameter_zero : circleParameter 0 = 1 := by
  simp only [circleParameter, AddCircle.homeomorphCircle_apply,
    AddCircle.coe_zero, AddCircle.toCircle_zero]

private theorem circleParameter_one : circleParameter 1 = 1 := by
  simp only [circleParameter, AddCircle.homeomorphCircle_apply,
    AddCircle.coe_period, AddCircle.toCircle_zero]

private theorem circleParameter_add (s t : ℝ) :
    circleParameter (s + t) = circleParameter s * circleParameter t := by
  simp only [circleParameter, AddCircle.homeomorphCircle_apply,
    AddCircle.coe_add, AddCircle.toCircle_add]

private theorem circleParameter_restrict (t : I) :
    circleParameter (t : ℝ) =
      KnotHolonomy.Topology.CircleFundamentalGroup.positiveLoop t := by
  simp only [circleParameter_exp, positiveLoop_apply]

private theorem homotopy_moving_loop_period_one
    (H : C(I × I, AddCircle (1 : ℝ)))
    (hLoop : ∀ s : I, H (s,0) = H (s,1))
    (hStart : ∀ b : I → ℝ, Continuous b →
      (∀ t : I, (b t : AddCircle (1 : ℝ)) = H (0,t)) →
      b 1 - b 0 = 1) :
    ∀ g : I → ℝ, Continuous g →
      (∀ t : I, (g t : AddCircle (1 : ℝ)) = H (1,t)) →
      g 1 - g 0 = 1 := by
  intro g hg hgq
  let p : ℝ → AddCircle (1 : ℝ) := fun r => (r : AddCircle (1 : ℝ))
  have hp : IsCoveringMap p := AddCircle.isCoveringMap_coe (1 : ℝ)
  let f : C(I, ℝ) := ⟨g,hg⟩
  let K : C(I × I, AddCircle (1 : ℝ)) :=
    { toFun := fun z => H (unitInterval.symm z.1,z.2)
      continuous_toFun := H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd) }
  have hK0 : ∀ t : I, K (0,t) = p (f t) := by
    intro t
    change H (unitInterval.symm (0 : I),t) = (g t : AddCircle (1 : ℝ))
    rw [unitInterval.symm_zero]
    exact (hgq t).symm
  let L : C(I × I, ℝ) := hp.liftHomotopy K f hK0
  have hLift : p ∘ L = K := hp.liftHomotopy_lifts K f hK0
  have hLiftAt (s t : I) : p (L (s,t)) = H (unitInterval.symm s,t) :=
    congr_fun hLift (s,t)
  have hL0 (t : I) : L (0,t) = g t :=
    hp.liftHomotopy_zero K f hK0 t
  let back : C(I, ℝ) :=
    { toFun := fun t => L ((1 : I),t)
      continuous_toFun := L.continuous.comp (continuous_const.prodMk continuous_id) }
  have hBack : ∀ t : I, (back t : AddCircle (1 : ℝ)) = H (0,t) := by
    intro t
    have ht := hLiftAt (1 : I) t
    change p (back t) = H (unitInterval.symm (1 : I),t) at ht
    simpa only [unitInterval.symm_one] using ht
  have hBackPeriod : back 1 - back 0 = 1 := hStart back back.continuous hBack
  let Δ : I → ℝ := fun s => L (s,1) - L (s,0)
  have hEnd1 : Continuous (fun s : I => L (s,(1 : I))) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have hEnd0 : Continuous (fun s : I => L (s,(0 : I))) :=
    L.continuous.comp (continuous_id.prodMk continuous_const)
  have hΔcont : Continuous Δ := hEnd1.sub hEnd0
  have hΔproj : ∀ s : I, p (Δ s) = 0 := by
    intro s
    change ((L (s,1) - L (s,0) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [AddCircle.coe_sub]
    apply sub_eq_zero.mpr
    calc
      (L (s,1) : AddCircle (1 : ℝ)) = H (unitInterval.symm s,1) := hLiftAt s 1
      _ = H (unitInterval.symm s,0) := (hLoop (unitInterval.symm s)).symm
      _ = (L (s,0) : AddCircle (1 : ℝ)) := (hLiftAt s 0).symm
  have hΔconstant : ∀ s s' : I, p (Δ s) = p (Δ s') :=
    fun s s' => (hΔproj s).trans (hΔproj s').symm
  have hΔ01 : Δ (0 : I) = Δ (1 : I) :=
    hp.const_of_comp hΔcont hΔconstant (0 : I) (1 : I)
  calc
    g 1 - g 0 = Δ (0 : I) := by simp only [Δ,hL0]
    _ = Δ (1 : I) := hΔ01
    _ = back 1 - back 0 := rfl
    _ = 1 := hBackPeriod


/-- Actual joint radial map, with its complement proof supplied below by SAME H.
This private foundational construction receives no smooth frame or class. -/
private def radialComplementMap
    (X : Type u) [TopologicalSpace X] [ChartedSpace Plane X]
    (i : X → SphereChart.E4) (hi : Continuous i) (K : Set SphereChart.E4)
    (epsilon : ℝ)
    (hAvoid : ∀ r : ℝ, 0 < r → r < epsilon →
      ∀ v : unitNormalTotalSpace X i, i v.val.1 + r • v.val.2 ∉ K) :
    C((Set.Ioo (0 : ℝ) epsilon) × unitNormalTotalSpace X i,
      ULift.{u} {x : SphereChart.E4 // x ∉ K}) :=
  ⟨fun rv => ULift.up ⟨i rv.2.val.1 + rv.1.val • rv.2.val.2,
      hAvoid rv.1.val rv.1.property.1 rv.1.property.2 rv.2⟩,
    continuous_uliftUp.comp
      (((hi.comp (continuous_subtype_val.fst.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.snd.comp continuous_snd))).subtype_mk _)⟩

private theorem circle_action_time_laws
    {Y : Type u} [TopologicalSpace Y] (Ru : C(Circle × Y,Y))
    (hOne : ∀ v : Y, Ru (1,v) = v)
    (hMul : ∀ z w : Circle, ∀ v : Y, Ru (z*w,v) = Ru (z,Ru (w,v))) :
    Continuous (fun tv : ℝ × Y => Ru (circleParameter tv.1,tv.2)) ∧
    (∀ v : Y, Ru (circleParameter 0,v) = v) ∧
    (∀ s t : ℝ, ∀ v : Y,
      Ru (circleParameter (s+t),v) = Ru (circleParameter s,Ru (circleParameter t,v))) ∧
    (∀ v : Y, Ru (circleParameter 1,v) = v) := by
  refine ⟨Ru.continuous.comp
    ((continuous_circleParameter.comp continuous_fst).prodMk continuous_snd),?_,?_,?_⟩
  · intro v
    rw [circleParameter_zero,hOne]
  · intro s t v
    rw [circleParameter_add,hMul]
  · intro v
    rw [circleParameter_one,hOne]

/-- A single positive small circle determines every circle of this actual
open radial cylinder, with arbitrary phase and moving loop basepoint. -/
private theorem cylinder_orbit_period_one
    (epsilon : ℝ) (Z : C((Set.Ioo (0 : ℝ) epsilon) × Circle,AddCircle (1 : ℝ)))
    (a : Set.Ioo (0 : ℝ) epsilon)
    (hSmall : ∀ ell : C(I,ℝ),
      (∀ t : I, (ell t : AddCircle (1 : ℝ)) = Z (a,positiveLoop t)) →
      ell 1 - ell 0 = 1) :
    ∀ (r : Set.Ioo (0 : ℝ) epsilon) (z : Circle),
      ∀ ell : C(I,ℝ),
        (∀ t : I, (ell t : AddCircle (1 : ℝ)) =
          Z (r,circleParameter (t : ℝ)*z)) →
        ell 1 - ell 0 = 1 := by
  intro r z ell hEll
  have hRadius : ∀ s : I,
      (1-(s:ℝ))*a.val + (s:ℝ)*r.val ∈ Set.Ioo (0 : ℝ) epsilon := by
    intro s
    have hs0 := s.property.1
    have hs1 := s.property.2
    have ha0 := a.property.1
    have haE := a.property.2
    have hr0 := r.property.1
    have hrE := r.property.2
    by_cases har : a.val ≤ r.val
    · have h1 := mul_nonneg hs0 (sub_nonneg.mpr har)
      have h2 := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr har)
      constructor <;> nlinarith
    · have hra : r.val ≤ a.val := le_of_lt (lt_of_not_ge har)
      have h1 := mul_nonneg hs0 (sub_nonneg.mpr hra)
      have h2 := mul_nonneg (sub_nonneg.mpr hs1) (sub_nonneg.mpr hra)
      constructor <;> nlinarith
  let radius : C(I,Set.Ioo (0 : ℝ) epsilon) :=
    ⟨fun s => ⟨(1-(s:ℝ))*a.val + (s:ℝ)*r.val,hRadius s⟩,
      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
        (continuous_subtype_val.mul continuous_const)).subtype_mk hRadius⟩
  have radius0 : radius (0 : I) = a := by
    apply Subtype.ext
    change (1-(0:ℝ))*a.val + (0:ℝ)*r.val = a.val
    ring
  have radius1 : radius (1 : I) = r := by
    apply Subtype.ext
    change (1-(1:ℝ))*a.val + (1:ℝ)*r.val = r.val
    ring
  let beta : Path (1 : Circle) z := Circle.path 1 z
  let H : C(I × I,AddCircle (1 : ℝ)) :=
    Z.comp ⟨fun st => (radius st.1,circleParameter (st.2 : ℝ)*beta st.1),
      (radius.continuous.comp continuous_fst).prodMk
        ((continuous_circleParameter.comp
          (continuous_subtype_val.comp continuous_snd)).mul
            (beta.continuous.comp continuous_fst))⟩
  have hH0 : ∀ t : I, H (0,t) = Z (a,positiveLoop t) := by
    intro t
    change Z (radius 0,circleParameter (t:ℝ)*beta 0) = _
    rw [radius0,beta.source,mul_one,circleParameter_restrict]
  have hH1 : ∀ t : I, H (1,t) = Z (r,circleParameter (t:ℝ)*z) := by
    intro t
    change Z (radius 1,circleParameter (t:ℝ)*beta 1) = _
    rw [radius1,beta.target]
  have hLoop : ∀ s : I, H (s,0) = H (s,1) := by
    intro s
    change Z (radius s,circleParameter 0*beta s) =
      Z (radius s,circleParameter 1*beta s)
    rw [circleParameter_zero,circleParameter_one]
  have hStart : ∀ b : I → ℝ, Continuous b →
      (∀ t : I, (b t : AddCircle (1 : ℝ)) = H (0,t)) →
      b 1 - b 0 = 1 := by
    intro b hb hbq
    exact hSmall ⟨b,hb⟩ (fun t => (hbq t).trans (hH0 t))
  exact homotopy_moving_loop_period_one H hLoop hStart ell ell.continuous
    (fun t => (hEll t).trans (hH1 t).symm)

/-- One original packet selection, with ALL old payload and SAME G/Ru/tube,
now supplying the actual degree premise used by equivariant averaging. -/
theorem ball_safe_packet_actual_normal_orbit_degree :
∀ (e : (Plane × Plane) ≃L[ℝ] SphereChart.E4)
          (c : Plane ≃L[ℝ] ℂ)
          (m : ℕ) (hm : 0 < m) (h2 : 2 ≤ m)
          (w : ClassicalSliceWitness.{u} (targetKnot m))
          (P : BallSafeChosenPacket m hm h2 w),
          ∃ cSigma : ChartedSpace Plane P.Sigma,
            letI : ChartedSpace Plane P.Sigma := cSigma
            ∃ hM : IsManifold (𝓡 2) ∞ P.Sigma,
              letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
              ContMDiff (𝓡 2) 𝓘(ℝ,SphereChart.E4) ∞ P.iSigma ∧
              (∀ p : P.Sigma, Injective
                (mfderiv (𝓡 2) 𝓘(ℝ,SphereChart.E4) P.iSigma p)) ∧
              ∃ C : Set (OpenPartialHomeomorph P.Sigma Plane),
                (∀ p : P.Sigma, ∃ d ∈ C, p ∈ d.source) ∧
                C ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ P.Sigma ∧
                (∀ d1 ∈ C, ∀ d2 ∈ C,
                  ∀ y ∈ (d1.symm.trans d2).source,
                    0 < LinearMap.det (fderiv ℝ (d1.symm.trans d2) y).toLinearMap) ∧
                ∃ A : ∀ p : P.Sigma, LocalNormalChartData e P.iSigma C p,
                  ∃ hZero : ∀ p : P.Sigma, ∀ y ∈ (A p).E.source,
                      y ∈ P.K ↔ ((A p).E y).2 = 0,
                    (∀ p q : P.Sigma,
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A q).E P.K
                        (hZero q) (fun _ hx => hx.2) =
                      overlapRelativeFunctional.{u} c (A p).E (A q).E (A p).E P.K
                        (hZero p) (fun _ hx => hx.1)) ∧
                    ∃ mu : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ,
                      ∃ F : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ)),
(
(
(((∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
                                              (gamma : Path x x) (Gamma : C(I, ℝ)),
                                              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                                              Gamma 1 - Gamma 0 = (mu (loopClassZ gamma) : ℝ)) ∧
                                            ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                                              mu (((H1ZFunctor.{u}).map (TopCat.ofHom
                                                  (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D))).hom
                                                (loopClassZ (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D))) = 1 ∧
                                              let gamma := (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) a D).map
                                                (globalPuncturedPatchInclusion.{u} c (A p).E P.K a D).continuous
                                              ∀ (r : ℝ) (hr : F (gamma 0) = (r : AddCircle (1 : ℝ))),
                                                let Gamma := (AddCircle.isCoveringMap_coe (1 : ℝ)).liftPath
                                                  (F.comp gamma.toContinuousMap) r hr
                                                Gamma 0 = r ∧
                                                  (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) ∧
                                                  Gamma 1 - r = 1) ∧
                        ∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
                          let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
                            (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
                              ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
                                (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
                          ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
                            ∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
                              (h y : AddCircle (1 : ℝ)) =
                                F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
(∀ p : P.Sigma, Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2) ∧
(∀ p : P.Sigma, (normalProjector P.Sigma P.iSigma p).range =
  normalPlane P.Sigma P.iSigma p) ∧
Continuous (fun p : P.Sigma => normalProjector P.Sigma P.iSigma p) ∧
∀ (p : P.Sigma) (a : Plane) (D : ProductBallData c (A p).E a),
  let T : Type := ↥(Metric.ball a D.ρ)
  let R : Type := BoundedRadius D.η
  let r0 : R := ⟨D.η / 2, by constructor <;> linarith [D.normal_positive]⟩
  let theta : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), AddCircle (1 : ℝ)) :=
    (AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)).symm.toContinuousMap.comp
      ((⟨ULift.down, continuous_uliftDown⟩ : C(ULift.{u} Circle, Circle)).comp
        (liftedPuncturedPatchCircleHomotopyEquiv c (A p).E P.K (hZero p) a D).toFun)
  ∃ J : ((T × R) × AddCircle (1 : ℝ)) ≃ₜ
      ULift.{u} (PuncturedPatch c (A p).E P.K a D),
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)),
      J (b,z) = ULift.up
        ((puncturedPatchHomeomorph c (A p).E P.K (hZero p) a D).symm
          (b.1,(puncturedDiskPolar D.η).symm
            ((AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)) z,b.2)))) ∧
    (∀ (b : T × R) (z : AddCircle (1 : ℝ)), theta (J (b,z)) = z) ∧
    ∃ h : C(ULift.{u} (PuncturedPatch c (A p).E P.K a D), ℝ),
      (∀ y : ULift.{u} (PuncturedPatch c (A p).E P.K a D),
        (h y : AddCircle (1 : ℝ)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) y) - theta y) ∧
      ∃ k : C(T, ℝ),
        (∀ v : T, k v = h (J ((v,r0),0))) ∧
      (∀ v : T, (k v : AddCircle (1 : ℝ)) =
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
      (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
        F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
          (F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) =
            ((h (J ((v,r),z)) - k v : ℝ) : AddCircle (1 : ℝ))) ∧
      ∃ H : C(I × ((T × R) × AddCircle (1 : ℝ)), AddCircle (1 : ℝ)),
        (∀ (t : I) (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (t,((v,r),z)) =
            F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r),z))) -
              (((t : ℝ) * (h (J ((v,r),z)) - k v) : ℝ) : AddCircle (1 : ℝ))) ∧
        (∀ (b : T × R) (z : AddCircle (1 : ℝ)), H (0,(b,z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J (b,z)))) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)), H (1,((v,r),z)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0))) + z) ∧
        (∀ (v : T) (r : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r),z)) - z = (k v : AddCircle (1 : ℝ))) ∧
        (∀ (t : I) (v : T), H (t,((v,r0),0)) =
          F ((globalPuncturedPatchInclusion.{u} c (A p).E P.K a D) (J ((v,r0),0)))) ∧
        (∀ (v : T) (r : R) (z w : AddCircle (1 : ℝ)),
          H (1,((v,r),z+w)) = H (1,((v,r),z)) + w) ∧
        (∀ (v : T) (r1 r2 : R) (z : AddCircle (1 : ℝ)),
          H (1,((v,r1),z)) = H (1,((v,r2),z)))
) ∧
let columns : SphereChart.E4 → SphereChart.E4 → Plane →L[ℝ] SphereChart.E4 :=
  fun a b =>
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).smulRight a +
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 1).smulRight b
let detTN : OpenPartialHomeomorph P.Sigma Plane → P.Sigma →
    SphereChart.E4 → SphereChart.E4 → ℝ := fun d p a b =>
  LinearMap.det
    (e.symm.toContinuousLinearMap.comp
      ((fderiv ℝ (fun z : Plane => P.iSigma (d.symm z)) (d p)).comp
        (ContinuousLinearMap.fst ℝ Plane Plane) +
        (columns a b).comp (ContinuousLinearMap.snd ℝ Plane Plane))).toLinearMap
∃ (oN : (p : P.Sigma) → Orientation ℝ (normalPlane P.Sigma P.iSigma p) (Fin 2))
    (quarterTurn : P.Sigma → (SphereChart.E4 →L[ℝ] SphereChart.E4))
    (R : C(Circle × normalTotalSpace P.Sigma P.iSigma, normalTotalSpace P.Sigma P.iSigma))
    (Ru : C(Circle × unitNormalTotalSpace P.Sigma P.iSigma, unitNormalTotalSpace P.Sigma P.iSigma)),
(Continuous quarterTurn ∧
  (∀ (p : P.Sigma) (d : OpenPartialHomeomorph P.Sigma Plane), d ∈ C → p ∈ d.source →
    ∀ b : Basis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p),
      b.orientation = oN p ↔ 0 < detTN d p (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ (p : P.Sigma) (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
    b.toBasis.orientation = oN p →
      quarterTurn p = InnerProductSpace.rankOne ℝ (b 1 : SphereChart.E4) (b 0 : SphereChart.E4) -
        InnerProductSpace.rankOne ℝ (b 0 : SphereChart.E4) (b 1 : SphereChart.E4)) ∧
  (∀ p : P.Sigma, (quarterTurn p).comp (quarterTurn p) = -(normalProjector P.Sigma P.iSigma p) ∧
    (quarterTurn p).range = normalPlane P.Sigma P.iSigma p ∧
    (∀ v ∈ tangentPlane P.Sigma P.iSigma p, quarterTurn p v = 0) ∧
    (∀ v w : SphereChart.E4, ⟪quarterTurn p v,w⟫_ℝ = -⟪v,quarterTurn p w⟫_ℝ) ∧
    (∀ v ∈ normalPlane P.Sigma P.iSigma p, ‖quarterTurn p v‖ = ‖v‖)) ∧
  (∀ (z : Circle) (v : normalTotalSpace P.Sigma P.iSigma),
    normalProjection P.Sigma P.iSigma (R (z,v)) = normalProjection P.Sigma P.iSigma v ∧
    (R (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    ‖(R (z,v)).val.2‖ = ‖v.val.2‖) ∧
  (∀ v : normalTotalSpace P.Sigma P.iSigma, R (1,v) = v) ∧
  (∀ (z w : Circle) (v : normalTotalSpace P.Sigma P.iSigma), R (z*w,v) = R (z,R (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : normalTotalSpace P.Sigma P.iSigma => R (z,v))) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma (Ru (z,v)) = unitNormalProjection P.Sigma P.iSigma v ∧
    (Ru (z,v)).val.2 = (z : ℂ).re • v.val.2 + (z : ℂ).im • quarterTurn v.val.1 v.val.2 ∧
    R (z,⟨v.val,v.property.1⟩) = ⟨(Ru (z,v)).val,(Ru (z,v)).property.1⟩) ∧
  (∀ v : unitNormalTotalSpace P.Sigma P.iSigma, Ru (1,v) = v) ∧
  (∀ (z w : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z*w,v) = Ru (z,Ru (w,v))) ∧
  (∀ z : Circle, Bijective (fun v : unitNormalTotalSpace P.Sigma P.iSigma => Ru (z,v))) ∧
  (∀ (v w : unitNormalTotalSpace P.Sigma P.iSigma),
    unitNormalProjection P.Sigma P.iSigma v = unitNormalProjection P.Sigma P.iSigma w →
      ∃! z : Circle, Ru (z,v) = w) ∧
  (∀ (z : Circle) (v : unitNormalTotalSpace P.Sigma P.iSigma), Ru (z,v) = v ↔ z = 1)) ∧
let cMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  LinearMap.toMatrix ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis)
    Complex.basisOneI c.toLinearEquiv.toLinearMap
let δc : ℝ := cMatrix.det
let «σ» : ℤ := if 0 < δc then 1 else -1
δc ≠ 0 ∧ («σ» = 1 ∨ «σ» = -1) ∧
∃ (muG : H1Z (ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) →ₗ[ℤ] ℤ)
  (G : C(ULift.{u} {x : SphereChart.E4 // x ∉ P.K}, AddCircle (1 : ℝ))),
  (∀ y, G y = «σ» • F y) ∧
  (∀ z, muG z = «σ» * mu z) ∧
  LinearMap.ker muG = LinearMap.ker mu ∧
  (∀ (x : ULift.{u} {x : SphereChart.E4 // x ∉ P.K})
      (gamma : Path x x) (Gamma : C(I, ℝ)),
    (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
      Gamma 1 - Gamma 0 = (muG (loopClassZ gamma) : ℝ)) ∧
  (
  ∀ (p : P.Sigma) (D : ProductBallData c (A p).E (0 : Plane)),
    ∃ ε0 : ℝ, 0 < ε0 ∧
      ∀ (b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p)),
        b.toBasis.orientation = oN p →
        ∀ ε : ℝ, 0 < ε → ε < ε0 →
          ∃ nu : C(Circle, PuncturedPatch c (A p).E P.K (0 : Plane) D),
            (∀ z : Circle, (nu z).val = P.iSigma p + ε •
              ((z : ℂ).re • (b 0 : SphereChart.E4) +
                (z : ℂ).im • (b 1 : SphereChart.E4))) ∧
            quarterTurn p (b 0 : SphereChart.E4) = (b 1 : SphereChart.E4) ∧
            ∃ v0 : unitNormalTotalSpace P.Sigma P.iSigma,
              v0.val.1 = p ∧ v0.val.2 = (b 0 : SphereChart.E4) ∧
              (∀ z : Circle,
                (nu z).val = P.iSigma p + ε • (Ru (z,v0)).val.2 ∧
                (nu z).val = P.iSigma p + ε •
                  (R (z,⟨v0.val,v0.property.1⟩)).val.2) ∧
            let localGamma := (positiveLoop.map nu.continuous).map
              (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) D))
            let gamma := localGamma.map
              (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) D).continuous
            loopClassZ localGamma = «σ» • loopClassZ
              (liftedPatchPositiveLoop.{u} c (A p).E P.K (hZero p) (0 : Plane) D) ∧
            mu (loopClassZ gamma) = «σ» ∧ muG (loopClassZ gamma) = 1 ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = F (gamma s)) →
                Gamma 1 - Gamma 0 = («σ» : ℝ)) ∧
            (∀ Gamma : C(I, ℝ),
              (∀ s, (Gamma s : AddCircle (1 : ℝ)) = G (gamma s)) →
                Gamma 1 - Gamma 0 = 1)
  ) ∧
let N := normalTotalSpace P.Sigma P.iSigma
let T : N → SphereChart.E4 := fun z => P.iSigma z.val.1 + z.val.2
∃ (epsilonTube : ℝ) (hEpsilonTube : 0 < epsilonTube),
  let D : Set N := {z | ‖z.val.2‖ < epsilonTube}
  ∃ hU : IsOpen (T '' D),
    let U : TopologicalSpace.Opens SphereChart.E4 := ⟨T '' D,hU⟩
    ∃ H : D ≃ₜ U,
      (∀ z : D, (H z).val = T z.val) ∧
      let piTube : U → P.Sigma := fun y => (H.symm y).val.val.1
      let nuTube : U → SphereChart.E4 := fun y => (H.symm y).val.val.2
      ContMDiff 𝓘(ℝ,SphereChart.E4) (𝓡 2) ∞ piTube ∧
      ContMDiff 𝓘(ℝ,SphereChart.E4) 𝓘(ℝ,SphereChart.E4) ∞ nuTube ∧
      (∀ y : U, nuTube y ∈ normalPlane P.Sigma P.iSigma (piTube y) ∧
        ‖nuTube y‖ < epsilonTube ∧ P.iSigma (piTube y) + nuTube y = y.val) ∧
      (∀ p : P.Sigma, ∃ hp : ‖(0 : SphereChart.E4)‖ < epsilonTube,
        let zp : D := ⟨⟨(p,0),(normalPlane P.Sigma P.iSigma p).zero_mem⟩,hp⟩
        (H zp).val = P.iSigma p ∧ piTube (H zp) = p ∧ nuTube (H zp) = 0) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ Set.range P.iSigma) ∧
      (∀ z : D, z.val.val.2 ≠ 0 → (H z).val ∉ P.K) ∧
      let Y := unitNormalTotalSpace P.Sigma P.iSigma
      let circleTime : ℝ → Circle := fun t =>
        AddCircle.homeomorphCircle (show (1 : ℝ) ≠ 0 from one_ne_zero)
          (t : AddCircle (1 : ℝ))
      let rho : ℝ → Y → Y := fun t v => Ru (circleTime t,v)
      Continuous (fun tv : ℝ × Y => rho tv.1 tv.2) ∧
      (∀ v : Y, rho 0 v = v) ∧
      (∀ s t : ℝ, ∀ v : Y, rho (s+t) v = rho s (rho t v)) ∧
      (∀ v : Y, rho 1 v = v) ∧
      ∀ (r : ℝ), 0 < r → r < epsilonTube →
        ∃ E : C(Y, ULift.{u} {x : SphereChart.E4 // x ∉ P.K}),
          (∀ v : Y, (E v).down.val = P.iSigma v.val.1 + r • v.val.2) ∧
          (∀ v : Y, ∀ ell : C(I, ℝ),
            (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
              G (E (rho (s : ℝ) v))) →
            ell 1 - ell 0 = 1) ∧
          let f : C(Y, AddCircle (1 : ℝ)) := G.comp E
          ∃ Q : C(Y, ℝ), ∃ g : C(Y, AddCircle (1 : ℝ)),
            (∀ v : Y, g v = f v + (Q v : AddCircle (1 : ℝ))) ∧
            ∀ t : ℝ, ∀ v : Y, g (rho t v) = (t : AddCircle (1 : ℝ)) + g v
) := by
  intro e c m hm h2 w P
  obtain ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
      hOld,hTube⟩ :=
    Task0304ActualPacketNormalTube.ball_safe_packet_actual_normal_tube e c m hm h2 w P
  letI : ChartedSpace Plane P.Sigma := cSigma
  letI : IsManifold (𝓡 2) ∞ P.Sigma := hM
  rcases hOld with ⟨hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,
    muG,G,hG,hMuG,hKer,hGAll,hLocal⟩
  have hRank : ∀ p : P.Sigma,
      Module.finrank ℝ (normalPlane P.Sigma P.iSigma p) = 2 := hEarlier.2.1
  have hActionCopy := hActions
  rcases hActionCopy with ⟨hQuarter,hOrientation,hBasis,hQuarterLaws,
    hRFormula,hROne,hRMul,hRBij,hRuFormula,hRuOne,hRuMul,hRuBij,hRuFiber,hRuFree⟩
  rcases hTube with ⟨epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,
    hCoordinates,hZeroSection,hOffRange,hOffK⟩
  have hAvoid : ∀ r : ℝ, 0 < r → r < epsilonTube →
      ∀ v : unitNormalTotalSpace P.Sigma P.iSigma,
        P.iSigma v.val.1 + r • v.val.2 ∉ P.K := by
    intro r hr hrTube v
    let n : normalTotalSpace P.Sigma P.iSigma :=
      ⟨(v.val.1,r • v.val.2),(normalPlane P.Sigma P.iSigma v.val.1).smul_mem r v.property.1⟩
    have hNorm : ‖n.val.2‖ = r := by
      change ‖r • v.val.2‖ = r
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr,v.property.2,mul_one]
    have hNonzero : n.val.2 ≠ 0 := by
      apply norm_pos_iff.mp
      rw [hNorm]
      exact hr
    let nd : {n : normalTotalSpace P.Sigma P.iSigma | ‖n.val.2‖ < epsilonTube} :=
      ⟨n,by
        change ‖n.val.2‖ < epsilonTube
        exact lt_of_eq_of_lt hNorm hrTube⟩
    have h := hOffRange nd hNonzero
    rw [hForward nd] at h
    intro hK
    exact h ⟨ULift.up ⟨P.iSigma v.val.1 + r • v.val.2,hK⟩,rfl⟩
  let radial := radialComplementMap P.Sigma P.iSigma hiSmooth.continuous
    P.K epsilonTube hAvoid
  have hTime := circle_action_time_laws Ru hRuOne hRuMul
  refine ⟨cSigma,hM,hiSmooth,hiImm,C,hCover,hMax,hPositive,A,hZero,hAgree,mu,F,
    hEarlier,oN,quarterTurn,R,Ru,hActions,hDelta,hSign,muG,G,hG,hMuG,hKer,hGAll,hLocal,
    epsilonTube,hEpsilonTube,hU,H,hForward,hPi,hNu,hCoordinates,hZeroSection,
    hOffRange,hOffK,hTime.1,hTime.2.1,hTime.2.2.1,hTime.2.2.2,?_⟩
  intro r hr hrTube
  let rr : Set.Ioo (0 : ℝ) epsilonTube := ⟨r,hr,hrTube⟩
  let E : C(unitNormalTotalSpace P.Sigma P.iSigma,
      ULift.{u} {x : SphereChart.E4 // x ∉ P.K}) :=
    radial.comp ((ContinuousMap.const _ rr).prodMk (ContinuousMap.id _))
  suffices hDegree : ∀ v : unitNormalTotalSpace P.Sigma P.iSigma,
      ∀ ell : C(I,ℝ),
        (∀ s : I, (ell s : AddCircle (1 : ℝ)) =
          G (E (Ru (circleParameter (s:ℝ),v)))) →
        ell 1 - ell 0 = 1 by
    let f : C(unitNormalTotalSpace P.Sigma P.iSigma,AddCircle (1 : ℝ)) := G.comp E
    obtain ⟨Q,g,hCorrection,hEquiv⟩ :=
      Task0304CircleEquivariantAveraging.exists_circle_equivariant_real_correction
        (unitNormalTotalSpace P.Sigma P.iSigma)
        (fun t v => Ru (circleParameter t,v))
        hTime.1 hTime.2.1 hTime.2.2.1 hTime.2.2.2 f hDegree
    exact ⟨E,fun _v => rfl,hDegree,Q,g,hCorrection,hEquiv⟩
  intro v ell hEll
  let p : P.Sigma := v.val.1
  let b : OrthonormalBasis (Fin 2) ℝ (normalPlane P.Sigma P.iSigma p) :=
    (oN p).finOrthonormalBasis (by norm_num) (hRank p)
  have hb : b.toBasis.orientation = oN p :=
    Orientation.finOrthonormalBasis_orientation (by norm_num) (hRank p) (oN p)
  have hTarget : (0,0) ∈ (A p).E.target := by
    rw [← (A p).center]
    exact (A p).E.map_source (A p).ambient_source
  obtain ⟨Dlocal⟩ := exists_productBallData c (A p).E 0 hTarget
  obtain ⟨epsilonLocal,hEpsilonLocal,hLocalRadius⟩ := hLocal p Dlocal
  let a : ℝ := min (r/2) (epsilonLocal/2)
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have har : a < r := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have haLocal : a < epsilonLocal :=
    lt_of_le_of_lt (min_le_right _ _) (by linarith)
  let aa : Set.Ioo (0 : ℝ) epsilonTube := ⟨a,ha,lt_trans har hrTube⟩
  obtain ⟨nuSmall,hNuSmall,hQuarterBasis,v0,hV0Base,hV0Vector,hNuAction,
    hClass,hMu,hMuGSmall,hFSmall,hGSmall⟩ := hLocalRadius b hb a ha haLocal
  let Z : C((Set.Ioo (0 : ℝ) epsilonTube) × Circle,AddCircle (1 : ℝ)) :=
    G.comp (radial.comp
      ⟨fun az => (az.1,Ru (az.2,v0)),
        continuous_fst.prodMk (Ru.continuous.comp
          (continuous_snd.prodMk continuous_const))⟩)
  let localGamma := (positiveLoop.map nuSmall.continuous).map
    (continuous_uliftUp (X := PuncturedPatch c (A p).E P.K (0 : Plane) Dlocal))
  let gamma := localGamma.map
    (globalPuncturedPatchInclusion.{u} c (A p).E P.K (0 : Plane) Dlocal).continuous
  have hGamma : ∀ s : I, gamma s = radial (aa,Ru (positiveLoop s,v0)) := by
    intro s
    apply ULift.ext
    apply Subtype.ext
    change (nuSmall (positiveLoop s)).val =
      P.iSigma (Ru (positiveLoop s,v0)).val.1 + a • (Ru (positiveLoop s,v0)).val.2
    have hBase : (Ru (positiveLoop s,v0)).val.1 = p :=
      ((hRuFormula (positiveLoop s) v0).1).trans hV0Base
    rw [hBase]
    exact (hNuAction (positiveLoop s)).1
  have hSmallPeriod : ∀ bLift : C(I,ℝ),
      (∀ s : I, (bLift s : AddCircle (1 : ℝ)) = Z (aa,positiveLoop s)) →
      bLift 1 - bLift 0 = 1 := by
    intro bLift hbLift
    apply hGSmall bLift
    intro s
    exact (hbLift s).trans (congrArg G (hGamma s).symm)
  have hSameBase : unitNormalProjection P.Sigma P.iSigma v0 =
      unitNormalProjection P.Sigma P.iSigma v := hV0Base
  obtain ⟨z,hz,_hzUnique⟩ := hRuFiber v0 v hSameBase
  apply cylinder_orbit_period_one epsilonTube Z aa hSmallPeriod rr z ell
  intro s
  have hs := hEll s
  change (ell s : AddCircle (1 : ℝ)) =
    G (E (Ru (circleParameter (s:ℝ),v))) at hs
  change (ell s : AddCircle (1 : ℝ)) =
    G (radial (rr,Ru (circleParameter (s:ℝ)*z,v0)))
  rw [hRuMul,hz]
  exact hs

end KnotHolonomy.ProofExecution20261021.Task0304ActualPacketNormalOrbitDegree
