import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Topology.UnitInterval
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalLinearMaps
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.LocalCompactHomology
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology Metric CategoryTheory DifferentialGeometry.Topology
open scoped unitInterval
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01IntegralPositiveNativeChartGerm

section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def transitionLinearBlend (L : E≃L[ℝ]F) (f : E→F) (s : I) (w : E) : F :=
  L w+(s:ℝ)•(f w-L w)

theorem transitionLinearBlend_zero (L : E≃L[ℝ]F) (f : E→F) (w : E) :
    transitionLinearBlend L f 0 w=L w := by simp [transitionLinearBlend]

theorem transitionLinearBlend_one (L : E≃L[ℝ]F) (f : E→F) (w : E) :
    transitionLinearBlend L f 1 w=f w := by simp [transitionLinearBlend]

theorem exists_transitionLinearization_radius (L : E≃L[ℝ]F) (f : E→F)
    (hf0 : f 0=0) (hf : HasFDerivAt f L.toContinuousLinearMap 0) :
    ∃ r:ℝ,0<r ∧ ∀ w:E,‖w‖≤r→w≠0→∀ s:I,transitionLinearBlend L f s w≠0 := by
  let M:ℝ:=‖L.symm.toContinuousLinearMap‖+1
  have hM:0<M:=by dsimp [M];positivity
  have hop:‖L.symm.toContinuousLinearMap‖≤M:=by dsimp [M];linarith
  let c:ℝ:=(2*M)⁻¹
  have hc:0<c:=inv_pos.mpr (mul_pos (by norm_num) hM)
  have hMc:M*c=1/2:=by
    dsimp [c]
    field_simp [hM.ne']
  obtain ⟨r,hr,hbound⟩:=Metric.eventually_nhds_iff.mp (hf.isLittleO.bound hc)
  refine ⟨r/2,half_pos hr,?_⟩
  intro w hw hw0 s he
  have hsmall:dist w (0:E)<r:=by
    rw [dist_zero_right]
    exact hw.trans_lt (half_lt_self hr)
  have herr:‖f w-L w‖≤c*‖w‖:=by
    have hh:=hbound hsmall
    change ‖f w-f 0-L (w-0)‖≤c*‖w-0‖ at hh
    simpa only [hf0,sub_zero] using hh
  have hlin:L w=-((s:ℝ)•(f w-L w)):=eq_neg_of_add_eq_zero_left he
  have hnorm:‖L w‖≤‖f w-L w‖:=calc
    ‖L w‖=‖-((s:ℝ)•(f w-L w))‖:=congrArg norm hlin
    _=(s:ℝ)*‖f w-L w‖:=by
      rw [norm_neg,norm_smul,Real.norm_of_nonneg s.property.1]
    _≤‖f w-L w‖:=mul_le_of_le_one_left (norm_nonneg _) s.property.2
  have hinv:‖w‖≤‖L.symm.toContinuousLinearMap‖*‖L w‖:=by
    have h:=L.symm.toContinuousLinearMap.le_opNorm (L w)
    change ‖L.symm (L w)‖≤‖L.symm.toContinuousLinearMap‖*‖L w‖ at h
    simpa only [ContinuousLinearEquiv.symm_apply_apply] using h
  have hwbound:‖w‖≤(1/2:ℝ)*‖w‖:=calc
    ‖w‖≤‖L.symm.toContinuousLinearMap‖*‖L w‖:=hinv
    _≤M*‖L w‖:=mul_le_mul_of_nonneg_right hop (norm_nonneg _)
    _≤M*‖f w-L w‖:=mul_le_mul_of_nonneg_left hnorm hM.le
    _≤M*(c*‖w‖):=mul_le_mul_of_nonneg_left herr hM.le
    _=(1/2:ℝ)*‖w‖:=by rw [←mul_assoc,hMc]
  linarith [norm_pos_iff.mpr hw0]


end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
theorem linearPreservesPuncture (A : E ≃L[ℝ] E) : MapsTo A ({(0:E)}ᶜ) ({(0:E)}ᶜ) :=
  fun _ hx h => hx (A.injective (h.trans (A.map_zero).symm))
theorem positive_linear_local_degree (A : E ≃L[ℝ] E) (hA : 0 < LinearMap.det A.toLinearMap)
    (d : ℕ) (hd : Module.finrank ℝ E = d) :
    integralRelativeHomologyMap d (A : C(E,E)) (linearPreservesPuncture A) = LinearMap.id := by
  have h := integralRelativeHomologyMap_linearEquiv_eq_det_sign A
  rw [hd,sign_pos hA] at h
  simpa using h

end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (e : OpenPartialHomeomorph E E) (A : E ≃L[ℝ] E)
variable (h0 : (0:E) ∈ e.source) (fix : e 0 = 0)
variable (r : ℝ) (hr : 0 < r) (sub : ball (0:E) r ⊆ e.source)
local notation "U" => ball (0:E) r
local notation "z" => (⟨(0:E),mem_ball_self hr⟩ : (U))
local notation "B" => ({z} : Set (U))ᶜ
local notation "T" => ({(0:E)} : Set E)ᶜ

def chartOnBall : C(U,E) := ⟨fun x => e x,e.continuousOn.mono sub |>.domRestrict⟩

def derivativeOnBall : C(U,E) := (A : C(E,E)).comp (singularSubspaceInclusion (U))

include h0 fix in
theorem chartOnBall_avoids : MapsTo (chartOnBall e r sub) (B) (T) := by
  intro x hx h
  apply hx
  apply Subtype.ext
  exact e.injOn (sub x.property) h0 (h.trans fix.symm)

theorem derivativeOnBall_avoids : MapsTo (derivativeOnBall A r) (B) (T) := by
  intro x hx h
  exact hx (Subtype.ext (A.injective (h.trans A.map_zero.symm)))

def centeredPuncturedLinearHomotopy
    (avoid : ∀ w:E, ‖w‖ ≤ r → w ≠ 0 → ∀ s:I, transitionLinearBlend A e s w ≠ 0) :
    (singularPairRestriction (derivativeOnBall A r) (derivativeOnBall_avoids A r hr)).Homotopy
    (singularPairRestriction (chartOnBall e r sub) (chartOnBall_avoids e h0 fix r hr sub)) where
  toFun p := ⟨transitionLinearBlend A e p.1 p.2.val.val,
    avoid p.2.val.val (le_of_lt (by
      have hx : dist p.2.val.val (0:E) < r := p.2.val.property
      rwa [dist_zero_right] at hx))
      (fun h => p.2.property (Subtype.ext h)) p.1⟩
  continuous_toFun := by
    have hS : Continuous (fun p : I × ↥(B) => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have hX : Continuous (fun p : I × ↥(B) => p.2.val) := continuous_subtype_val.comp continuous_snd
    have hL : Continuous (fun p : I × ↥(B) => A p.2.val.val) :=
      A.continuous.comp (continuous_subtype_val.comp hX)
    have hF : Continuous (fun p : I × ↥(B) => e p.2.val.val) :=
      (chartOnBall e r sub).continuous.comp hX
    exact (hL.add (hS.smul (hF.sub hL))).subtype_mk _
  map_zero_left x := Subtype.ext (transitionLinearBlend_zero A e x.val.val)
  map_one_left x := Subtype.ext (transitionLinearBlend_one A e x.val.val)

include h0 fix in
theorem centeredGerm_onBall_localMap (n : ℕ)
    (avoid : ∀ w:E, ‖w‖ ≤ r → w ≠ 0 → ∀ s:I, transitionLinearBlend A e s w ≠ 0) :
    integralRelativeHomologyMap (n+1) (chartOnBall e r sub) (chartOnBall_avoids e h0 fix r hr sub) =
    integralRelativeHomologyMap (n+1) (derivativeOnBall A r) (derivativeOnBall_avoids A r hr) := by
  letI : Subsingleton (integralSingularHomology (n+1) E) :=
    integralSingularHomology_subsingleton_of_contractible _ (Nat.succ_ne_zero n) E
  exact (integralRelativeHomologyMap_eq_of_restriction_homotopic n _ _ _ _ _ _
    ⟨centeredPuncturedLinearHomotopy e A h0 fix r hr sub avoid⟩).symm


end

section
theorem local_targetPoint_cast {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    (n : ℕ) (U : Set X) (f : C(X,E)) {a b : E} (hab : a = b)
    (fa : MapsTo f U ({a}ᶜ)) (fb : MapsTo f U ({b}ᶜ)) (x : integralRelativeHomology n U) :
    (eqToHom (congrArg (integralLocalHomology n) hab)).hom (integralRelativeHomologyMap n f fa x) =
      integralRelativeHomologyMap n f fb x := by
  subst b
  rfl

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A genuine centered local chart germ of positive Jacobian acts as the identity
on the original integral local homology in the ambient dimension. Hence it
fixes the original cube, not just an abstract sign chosen for a line. -/
theorem centered_positive_chart_local_degree (e : OpenPartialHomeomorph E E)
    (h0 : (0:E) ∈ e.source) (fix : e 0 = 0) (A : E ≃L[ℝ] E)
    (der : HasFDerivAt e A.toContinuousLinearMap (0:E)) (det : 0 < LinearMap.det A.toLinearMap)
    (n : ℕ) (dim : Module.finrank ℝ E = n+1) :
    (eqToHom (congrArg (integralLocalHomology (n+1)) fix)).hom.comp
      (integralLocalHomologyOpenPartialHomeomorphIso (n+1) e 0 h0).hom.hom = LinearMap.id := by
  obtain ⟨R,hR,hRall⟩ := exists_transitionLinearization_radius A e fix der
  obtain ⟨s,hs,ss⟩ := Metric.isOpen_iff.mp e.open_source 0 h0
  let r := min R s
  have hr : 0 < r := lt_min hR hs
  have sub : ball (0:E) r ⊆ e.source := (ball_subset_ball (min_le_right _ _)).trans ss
  have aa (x:E) (hx : ‖x‖ ≤ r) (hnx : x ≠ 0) (t : I) :
      transitionLinearBlend A e t x ≠ 0 := hRall x (hx.trans (min_le_left _ _)) hnx t
  let nc := integralLocalHomologyNeighborhoodIso (n+1) (0:E) (ball (0:E) r) isOpen_ball (mem_ball_self hr)
  let c := integralLocalHomologyOpenPartialHomeomorphIso (n+1) e (0:E) h0
  have step :
      c.hom.hom.comp nc.hom.hom =
        integralRelativeHomologyMap (n+1) (chartOnBall e r sub)
          (show MapsTo (chartOnBall e r sub)
            ({(⟨(0:E),mem_ball_self hr⟩ : ball (0:E) r)}ᶜ) ({e 0}ᶜ) from
            fun x hx h => hx (Subtype.ext (e.injOn (sub x.property) h0 h))) :=
    integralLocalHomologyOpenPartialHomeomorphIso_comp_neighborhood
      (n+1) e 0 (ball 0 r) isOpen_ball (mem_ball_self hr) sub
  have dl :
      integralRelativeHomologyMap (n+1) (derivativeOnBall A r) (derivativeOnBall_avoids A r hr) =
        nc.hom.hom := by
    calc
      _ = (integralRelativeHomologyMap (n+1) (A : C(E,E)) (linearPreservesPuncture A)).comp
          nc.hom.hom := integralRelativeHomologyMap_comp (n+1) _ _
          (neighborhoodPointComplement_mapsTo 0 (ball (0:E) r) (mem_ball_self hr))
          (linearPreservesPuncture A)
      _ = nc.hom.hom := by rw [positive_linear_local_degree A det (n+1) dim,LinearMap.id_comp]
  apply LinearMap.ext
  intro y
  obtain ⟨x,hx⟩ := nc.toLinearEquiv.surjective y
  change nc.hom.hom x = y at hx
  rw [←hx]
  change (eqToHom (congrArg (integralLocalHomology (n+1)) fix)).hom (c.hom.hom (nc.hom.hom x)) =
    nc.hom.hom x
  calc
    _ = integralRelativeHomologyMap (n+1) (chartOnBall e r sub)
        (chartOnBall_avoids e h0 fix r hr sub) x := by
      exact (congrArg (eqToHom (congrArg (integralLocalHomology (n+1)) fix)).hom
        (LinearMap.congr_fun step x)).trans (local_targetPoint_cast _ _ _ fix _ _ x)
    _ = nc.hom.hom x := LinearMap.congr_fun
      ((centeredGerm_onBall_localMap e A h0 fix r hr sub n aa).trans dl) x


end

section
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual overlap transition with the two original basepoints translated
to the origin. Only coordinates are recentered; the map is not replaced. -/
def actualCenteredOverlap (e : OpenPartialHomeomorph E E) (p : E) :
    OpenPartialHomeomorph E E :=
  ((Homeomorph.addRight p).toOpenPartialHomeomorph.trans e).trans
    (Homeomorph.subRight (e p)).toOpenPartialHomeomorph

theorem actualCenteredOverlap_apply (e : OpenPartialHomeomorph E E) (p w : E) :
    actualCenteredOverlap e p w = e (w+p) - e p := rfl

theorem actualCenteredOverlap_source_zero (e : OpenPartialHomeomorph E E) (p : E) (hp : p ∈ e.source) :
    (0:E) ∈ (actualCenteredOverlap e p).source := by
  change (0:E) ∈ univ ∩ (fun x : E => x+p) ⁻¹' e.source ∧ _ ∈ univ
  exact ⟨⟨trivial,by simpa only [mem_preimage,zero_add] using hp⟩,trivial⟩

theorem actualCenteredOverlap_zero (e : OpenPartialHomeomorph E E) (p : E) :
    actualCenteredOverlap e p 0 = 0 := by rw [actualCenteredOverlap_apply,zero_add,sub_self]

theorem actualCenteredOverlap_derivative (e : OpenPartialHomeomorph E E) (p : E)
    (L : E →L[ℝ] E) (h : HasFDerivAt e L p) :
    HasFDerivAt (actualCenteredOverlap e p) L (0:E) := by
  have u : HasFDerivAt (fun z : E => z+p) (ContinuousLinearMap.id ℝ E) 0 :=
    (hasFDerivAt_id (0:E)).add_const p
  have t : HasFDerivAt e L ((0:E)+p) := by simpa only [zero_add] using h
  have out := (t.comp 0 u).sub_const (e p)
  rw [show (actualCenteredOverlap e p : E → E) = (fun x => e (x+p)-e p) from
    funext (actualCenteredOverlap_apply e p)]
  simpa only [ContinuousLinearMap.comp_id,Function.comp_apply] using out

theorem actual_positive_translated_transition_local_id (e : OpenPartialHomeomorph E E)
    (p : E) (hp : p ∈ e.source) (smooth : DifferentiableAt ℝ e p)
    (pos : 0 < LinearMap.det (fderiv ℝ e p).toLinearMap)
    (n : ℕ) (dim : Module.finrank ℝ E = n+1) :
    (eqToHom (congrArg (integralLocalHomology (n+1)) (actualCenteredOverlap_zero e p))).hom.comp
      (integralLocalHomologyOpenPartialHomeomorphIso (n+1) (actualCenteredOverlap e p) 0
        (actualCenteredOverlap_source_zero e p hp)).hom.hom = LinearMap.id := by
  let A := (fderiv ℝ e p).toContinuousLinearEquivOfDetNeZero pos.ne'
  exact centered_positive_chart_local_degree (actualCenteredOverlap e p)
    (actualCenteredOverlap_source_zero e p hp) (actualCenteredOverlap_zero e p) A
    (actualCenteredOverlap_derivative e p _ smooth.hasFDerivAt) pos n dim


end

section
variable {X E : Type} [TopologicalSpace X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The actual overlap of the two chart objects, at the actual retained point. -/
abbrev actualRelativeChartOverlap (e f : OpenPartialHomeomorph X E) := e.symm.trans f

theorem actualRelativeChartOverlap_source (e f : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source) : e p ∈ (actualRelativeChartOverlap e f).source := by
  refine ⟨e.map_source he,?_⟩
  change e.symm (e p) ∈ f.source
  rw [e.left_inv he]
  exact hf

/-- The actual recentered transition sends each original local class to itself.
The hypotheses are differentiability and positive determinant of the actual
overlap, not a choice of comparison morphism or homology generator. -/
theorem actual_positive_chart_overlap_preserves_class (e f : OpenPartialHomeomorph X E) (p : X)
    (he : p ∈ e.source) (hf : p ∈ f.source)
    (hd : DifferentiableAt ℝ (actualRelativeChartOverlap e f) (e p))
    (pos : 0 < LinearMap.det (fderiv ℝ (actualRelativeChartOverlap e f) (e p)).toLinearMap)
    (n : ℕ) (dim : Module.finrank ℝ E = n+1) (c : integralLocalHomology (n+1) (0:E)) :
    (eqToHom (congrArg (integralLocalHomology (n+1))
      (actualCenteredOverlap_zero (actualRelativeChartOverlap e f) (e p)))).hom
      ((integralLocalHomologyOpenPartialHomeomorphIso (n+1)
        (actualCenteredOverlap (actualRelativeChartOverlap e f) (e p)) 0
        (actualCenteredOverlap_source_zero _ _ (actualRelativeChartOverlap_source e f p he hf))).hom.hom c) = c :=
  LinearMap.congr_fun (actual_positive_translated_transition_local_id (actualRelativeChartOverlap e f)
    (e p) (actualRelativeChartOverlap_source e f p he hf) hd pos n dim) c


end

/-- Convenient dimension-two specialization. The original local H₂ map of the
genuine recentered nonlinear coordinate change is the identity integrally. -/
theorem actual_positive_nonlinear_local_H2_id
    (e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (p : EuclideanSpace ℝ (Fin 2)) (hp : p ∈ e.source)
    (hd : DifferentiableAt ℝ e p) (pos : 0 < LinearMap.det (fderiv ℝ e p).toLinearMap) :
    (eqToHom (congrArg (integralLocalHomology 2) (actualCenteredOverlap_zero e p))).hom.comp
      (integralLocalHomologyOpenPartialHomeomorphIso 2 (actualCenteredOverlap e p) 0
        (actualCenteredOverlap_source_zero e p hp)).hom.hom = LinearMap.id :=
  actual_positive_translated_transition_local_id e p hp hd pos 1 (by simp)
  
#print axioms exists_transitionLinearization_radius
#print axioms centeredGerm_onBall_localMap
#print axioms centered_positive_chart_local_degree
#print axioms actual_positive_translated_transition_local_id
#print axioms actual_positive_chart_overlap_preserves_class
#print axioms actual_positive_nonlinear_local_H2_id
end KnotHolonomy.ContractRevision20261117.SourceForward0306.CT01IntegralPositiveNativeChartGerm
