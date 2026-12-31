import KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieSeparation
import KnotHolonomy.Unknotting.DiagramEquivalence.CuspGeometry
import KnotHolonomy.Unknotting.DiagramEquivalence.FiniteDiagramCrossings
import KnotHolonomy.Unknotting.DiagramEquivalence.ProjectionDiagram
import Mathlib.Data.Fin.Tuple.Embedding

/-!
# Literal critical event sets of a generic projected movie

Closedness is proved before finiteness. Diagonal limits are excluded using
actual local immersion or the proved cusp jet/Rolle geometry, not by adding
a diagonal-avoidance hypothesis.
-/

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

namespace KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieFiniteness
open PlanarMovieJets GenericPlanarMovie PlanarMovieSeparation

abbrev CircleConfig (n : ℕ) := ℝ × (Fin n → Circle)

/-- Actual regularity conditions for a planar slice, with no event-finiteness data. -/
structure RegularSlice (H : Homotopy) (a : Param) (t : ℝ) : Prop where
  velocity_nonzero : ∀ p : Circle, circleVelocity H a t p ≠ 0
  tangent_nonzero : ∀ p q : Circle, p ≠ q → planeFamily H a t p = planeFamily H a t q →
    detPlane (circleVelocity H a t p) (circleVelocity H a t q) ≠ 0
  noTriple : ∀ nodes : Fin 3 → Circle, Injective nodes →
    ¬ (∀ i, planeFamily H a t (nodes i) = planeFamily H a t (nodes 0))

variable {H : Homotopy}

theorem planeFamily_contMDiff
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Plane) ∞
      (fun p : ℝ × Circle => planeFamily H a p.1 p.2) := by
  have he : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (JetPerturbation.vectorEval a) :=
    JetPerturbation.vectorEval_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  exact PlanarLift.projection.contMDiff.comp
    (hH.add ((beta_contDiff.contMDiff.comp contMDiff_fst).smul (he.comp contMDiff_snd)))

/-- The intrinsic actual angular velocity is jointly continuous on time × Circle. -/
theorem velocity_continuous
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) :
    Continuous (fun p : ℝ × Circle => circleVelocity H a p.1 p.2) := by
  let q : ℝ × ℝ → ℝ × Circle := Prod.map id Circle.exp
  have hq : Topology.IsQuotientMap q :=
    (IsOpenMap.id.prodMap isLocalHomeomorph_circleExp.isOpenMap).isQuotientMap
      (continuous_id.prodMap Circle.exp.continuous)
      (Function.surjective_id.prodMap Circle.exp_surjective)
  apply hq.continuous_iff.mpr
  change Continuous (fun x : ℝ × ℝ => circleVelocity H a x.1 (Circle.exp x.2))
  have hc : Continuous (fun x : ℝ × ℝ => planeJet H 1 (a,x)) :=
    (planeJet_contDiff hH 1).continuous.comp (continuous_const.prodMk continuous_id)
  simpa only [circleVelocity_exp hH] using hc

theorem fixedJet_contDiff
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) (n : ℕ) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => planeJet H n (a,x)) :=
  (planeJet_contDiff hH n).comp (contDiff_const.prodMk contDiff_id)

/-- The cusp-geometry source derivative is the actual next angular jet. -/
theorem sourceDeriv_fixedJet
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (n : ℕ) (x : ℝ × ℝ) :
    CuspGeometry.sourceDeriv (fun p => planeJet H n (a,p)) x = planeJet H (n+1) (a,x) := by
  exact (CuspGeometry.sourceDeriv_hasDerivAt (fixedJet_contDiff hH a n) x.1 x.2).unique
    (planeJet_hasDerivAt hH n a x.1 x.2)

/-- Actual angular jets are transported through the affine recentering used by cusp geometry. -/
theorem sourceDeriv_shiftedJet
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (n : ℕ) (c x : ℝ × ℝ) :
    CuspGeometry.sourceDeriv (fun p => planeJet H n (a,p+c)) x = planeJet H (n+1) (a,x+c) :=
  (CuspGeometry.sourceDeriv_translate (fixedJet_contDiff hH a n) c x).trans
    (sourceDeriv_fixedJet hH a n (x+c))

theorem interior_of_zero_velocity {a : Param}
    (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {p : Circle} (hv : circleVelocity H a t p = 0) :
    t ∈ Ioo (0 : ℝ) 1 := by
  have hn0 : t ≠ 0 := fun he => h0.velocity_nonzero p (by simpa only [he] using hv)
  have hn1 : t ≠ 1 := fun he => h1.velocity_nonzero p (by simpa only [he] using hv)
  exact ⟨lt_of_le_of_ne ht.1 hn0.symm, lt_of_le_of_ne ht.2 hn1⟩

/-- Every actual cusp in the closed movie interval has the proved nondegenerate 2/3-jet. -/
theorem cusp_det_at
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    {t θ : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hv : circleVelocity H a t (Circle.exp θ) = 0) :
    detPlane (planeJet H 2 (a,(t,θ))) (planeJet H 3 (a,(t,θ))) ≠ 0 := by
  let x : AngleConfig 1 := (t,fun _ => θ)
  have hx : x ∈ domain 1 :=
    ⟨interior_of_zero_velocity h0 h1 ht hv, fun _ _ _ => Subsingleton.elim _ _⟩
  have hz : test riTest H (a,x) = 0 := by
    change planeJet H 1 (a,(t,θ)) = 0
    rwa [← circleVelocity_exp hH a t θ]
  exact hgood.base.cusp_nondegenerate hH x hx hz

/-- A regular actual branch has a uniform time/source injectivity neighborhood. -/
theorem local_injective_of_velocity_ne_zero
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) (t : ℝ) (p : Circle) (hv : circleVelocity H a t p ≠ 0) :
    ∃ U ∈ 𝓝 (t,p), ∀ s q r, (s,q) ∈ U → (s,r) ∈ U →
      planeFamily H a s q = planeFamily H a s r → q = r := by
  obtain ⟨θ,rfl⟩ := Circle.exp_surjective p
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (planeFamily H a t) :=
    (planeFamily_contMDiff hH a).comp (contMDiff_const.prodMk contMDiff_id)
  have hd : HasDerivAt ((planeFamily H a t) ∘ Circle.exp) (planeJet H 1 (a,(t,θ))) θ := by
    simpa only [Function.comp_def, planeJet_zero] using planeJet_hasDerivAt hH 0 a t θ
  have hr := circle_isDiffImmersionAt_of_angular_hasDerivAt hs hd
    (by simpa only [circleVelocity_exp hH] using hv)
  obtain ⟨U,hU,hi,_⟩ := circle_parameterized_local_embedding (planeFamily_contMDiff hH a) hr
  exact ⟨U,hU,hi⟩

/-- The actual cusp Rolle estimates give genuine time × Circle neighborhoods,
using the open angular covering map; no diagonal avoidance is assumed. -/
theorem cusp_circle_neighborhood
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t : ℝ) (p : Circle) (ht : t ∈ Icc (0 : ℝ) 1) (hv : circleVelocity H a t p = 0) :
    ∃ U ∈ 𝓝 (t,p),
      (∀ s q r u, (s,q) ∈ U → (s,r) ∈ U → (s,u) ∈ U → q ≠ r → q ≠ u → r ≠ u →
        planeFamily H a s q = planeFamily H a s r → planeFamily H a s q = planeFamily H a s u → False) ∧
      (∀ s q r, (s,q) ∈ U → (s,r) ∈ U → q ≠ r → planeFamily H a s q = planeFamily H a s r →
        detPlane (circleVelocity H a s q) (circleVelocity H a s r) ≠ 0) := by
  obtain ⟨θ,rfl⟩ := Circle.exp_surjective p
  let c : ℝ × ℝ := (t,θ)
  let γ : ℝ × ℝ → Plane := fun q => planeJet H 0 (a,q+c)
  have hγ : ContDiff ℝ ∞ γ := (fixedJet_contDiff hH a 0).comp (contDiff_id.add contDiff_const)
  have hs1 : CuspGeometry.sourceDeriv γ = fun q => planeJet H 1 (a,q+c) :=
    funext (sourceDeriv_shiftedJet hH a 0 c)
  have hs2 : CuspGeometry.sourceDeriv (CuspGeometry.sourceDeriv γ) =
      fun q => planeJet H 2 (a,q+c) := by
    rw [hs1]
    exact funext (sourceDeriv_shiftedJet hH a 1 c)
  have hs3 : CuspGeometry.sourceDeriv (CuspGeometry.sourceDeriv (CuspGeometry.sourceDeriv γ)) =
      fun q => planeJet H 3 (a,q+c) := by
    rw [hs2]
    exact funext (sourceDeriv_shiftedJet hH a 2 c)
  have hdet : detPlane (CuspGeometry.sourceDeriv (CuspGeometry.sourceDeriv γ) (0,0))
      (CuspGeometry.sourceDeriv (CuspGeometry.sourceDeriv (CuspGeometry.sourceDeriv γ)) (0,0)) ≠ 0 := by
    rw [hs3,hs2]
    simpa only [c,Prod.mk_zero_zero,zero_add] using cusp_det_at hH hgood h0 h1 ht hv
  obtain ⟨ε,hε,hthree,htwo⟩ := CuspGeometry.exists_cusp_separation hγ hdet
  let V : Set Circle := Circle.exp '' Ioo (θ-ε) (θ+ε)
  have hV : IsOpen V := isLocalHomeomorph_circleExp.isOpenMap _ isOpen_Ioo
  let U : Set (ℝ × Circle) := Ioo (t-ε) (t+ε) ×ˢ V
  have hU : U ∈ 𝓝 (t,Circle.exp θ) := (isOpen_Ioo.prod hV).mem_nhds
    ⟨⟨by linarith,by linarith⟩, θ, ⟨by linarith,by linarith⟩,rfl⟩
  refine ⟨U,hU,?_,?_⟩
  · intro s q r u hq hr hu hqr hqu hru heqr hequ
    obtain ⟨α,hα,rfl⟩ := hq.2
    obtain ⟨β,hβ,rfl⟩ := hr.2
    obtain ⟨δ,hδ,rfl⟩ := hu.2
    have hs : s-t ∈ Ioo (-ε) ε := ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
    have ha : α-θ ∈ Ioo (-ε) ε := ⟨by linarith [hα.1],by linarith [hα.2]⟩
    have hb : β-θ ∈ Ioo (-ε) ε := ⟨by linarith [hβ.1],by linarith [hβ.2]⟩
    have hd : δ-θ ∈ Ioo (-ε) ε := ⟨by linarith [hδ.1],by linarith [hδ.2]⟩
    apply hthree (s-t) hs (α-θ) ha (β-θ) hb (δ-θ) hd
    · exact fun he => hqr (congrArg Circle.exp (by linarith))
    · exact fun he => hqu (congrArg Circle.exp (by linarith))
    · exact fun he => hru (congrArg Circle.exp (by linarith))
    · simpa [γ,c,planeJet_zero] using heqr
    · simpa [γ,c,planeJet_zero] using hequ
  · intro s q r hq hr hqr heqr
    obtain ⟨α,hα,rfl⟩ := hq.2
    obtain ⟨β,hβ,rfl⟩ := hr.2
    have hs : s-t ∈ Ioo (-ε) ε := ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩
    have ha : α-θ ∈ Ioo (-ε) ε := ⟨by linarith [hα.1],by linarith [hα.2]⟩
    have hb : β-θ ∈ Ioo (-ε) ε := ⟨by linarith [hβ.1],by linarith [hβ.2]⟩
    have hn := htwo (s-t) hs (α-θ) ha (β-θ) hb
      (fun he => hqr (congrArg Circle.exp (by linarith)))
      (by simpa [γ,c,planeJet_zero] using heqr)
    simpa only [hs1,c,Prod.mk_add_mk,sub_add_cancel,← circleVelocity_exp hH] using hn


/-- Uniform exclusion of tangential double points near any source diagonal point. -/
theorem no_tangent_double_near_diagonal
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t : ℝ) (p : Circle) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ U ∈ 𝓝 (t,p), ∀ s q r, (s,q) ∈ U → (s,r) ∈ U → q ≠ r →
      planeFamily H a s q = planeFamily H a s r →
      detPlane (circleVelocity H a s q) (circleVelocity H a s r) ≠ 0 := by
  by_cases hv : circleVelocity H a t p = 0
  · obtain ⟨U,hU,_,hno⟩ := cusp_circle_neighborhood hH hgood h0 h1 t p ht hv
    exact ⟨U,hU,hno⟩
  · obtain ⟨U,hU,hi⟩ := local_injective_of_velocity_ne_zero hH a t p hv
    exact ⟨U,hU,fun s q r hq hr hqr he => (hqr (hi s q r hq hr he)).elim⟩

/-- Uniform exclusion of actual triple points near a full source diagonal. -/
theorem no_triple_near_diagonal
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t : ℝ) (p : Circle) (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ U ∈ 𝓝 (t,p), ∀ s q r u, (s,q) ∈ U → (s,r) ∈ U → (s,u) ∈ U →
      q ≠ r → q ≠ u → r ≠ u → planeFamily H a s q = planeFamily H a s r →
      planeFamily H a s q = planeFamily H a s u → False := by
  by_cases hv : circleVelocity H a t p = 0
  · obtain ⟨U,hU,hno,_⟩ := cusp_circle_neighborhood hH hgood h0 h1 t p ht hv
    exact ⟨U,hU,hno⟩
  · obtain ⟨U,hU,hi⟩ := local_injective_of_velocity_ne_zero hH a t p hv
    exact ⟨U,hU,fun s q r u hq hr _ hqr _ _ he _ => hqr (hi s q r hq hr he)⟩

/-- No branch of an actual double point is a cusp, including the regular endpoints. -/
theorem double_velocity_ne_zero_on_Icc
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (p q : Circle) (hpq : p ≠ q)
    (he : planeFamily H a t p = planeFamily H a t q) : circleVelocity H a t p ≠ 0 := by
  by_cases he0 : t = 0
  · simpa only [he0] using h0.velocity_nonzero p
  by_cases he1 : t = 1
  · simpa only [he1] using h1.velocity_nonzero p
  exact double_circle_velocity_ne_zero hH hgood.base t
    ⟨lt_of_le_of_ne ht.1 (Ne.symm he0),lt_of_le_of_ne ht.2 he1⟩ hpq he

/-- Ordered actual RI points; a one-entry circle tuple is used for a common angle-cover API. -/
def riPoints (H : Homotopy) (a : Param) : Set (CircleConfig 1) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ circleVelocity H a z.1 (z.2 0) = 0}

/-- Ordered actual tangential double points on the closed movie interval. -/
def riiPoints (H : Homotopy) (a : Param) : Set (CircleConfig 2) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ z.2 0 ≠ z.2 1 ∧
    planeFamily H a z.1 (z.2 0) = planeFamily H a z.1 (z.2 1) ∧
    detPlane (circleVelocity H a z.1 (z.2 0)) (circleVelocity H a z.1 (z.2 1)) = 0}

/-- Ordered actual triple points on the closed movie interval. -/
def riiiPoints (H : Homotopy) (a : Param) : Set (CircleConfig 3) :=
  {z | z.1 ∈ Icc (0 : ℝ) 1 ∧ Injective z.2 ∧
    ∀ i, planeFamily H a z.1 (z.2 i) = planeFamily H a z.1 (z.2 0)}

private theorem continuous_configEval {n : ℕ} (i : Fin n) :
    Continuous (fun z : CircleConfig n => (z.1,z.2 i)) :=
  continuous_fst.prodMk ((continuous_apply i).comp continuous_snd)

private theorem continuous_configPosition
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) {n : ℕ} (i : Fin n) :
    Continuous (fun z : CircleConfig n => planeFamily H a z.1 (z.2 i)) :=
  (planeFamily_contMDiff hH a).continuous.comp (continuous_configEval i)

private theorem continuous_configVelocity
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) {n : ℕ} (i : Fin n) :
    Continuous (fun z : CircleConfig n => circleVelocity H a z.1 (z.2 i)) :=
  (velocity_continuous hH a).comp (continuous_configEval i)

private theorem continuous_configDet
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    (a : Param) {n : ℕ} (i j : Fin n) :
    Continuous (fun z : CircleConfig n =>
      detPlane (circleVelocity H a z.1 (z.2 i)) (circleVelocity H a z.1 (z.2 j))) := by
  have hi := continuous_configVelocity hH a i
  have hj := continuous_configVelocity hH a j
  exact (((continuous_apply 0).comp hi).mul ((continuous_apply 1).comp hj)).sub
    (((continuous_apply 1).comp hi).mul ((continuous_apply 0).comp hj))

/-- RI closedness follows from the actual continuous velocity. -/
theorem isClosed_riPoints
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) :
    IsClosed (riPoints H a) :=
  (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_eq (continuous_configVelocity hH a 0) continuous_const)

/-- RII closedness is proved, including diagonal limits at actual cusps. -/
theorem isClosed_riiPoints
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1) :
    IsClosed (riiPoints H a) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases ht : z.1 ∈ Icc (0 : ℝ) 1
  · by_cases he : planeFamily H a z.1 (z.2 0) = planeFamily H a z.1 (z.2 1)
    · by_cases hd : detPlane (circleVelocity H a z.1 (z.2 0)) (circleVelocity H a z.1 (z.2 1)) = 0
      · by_cases hn : z.2 0 ≠ z.2 1
        · exact (hz ⟨ht,hn,he,hd⟩).elim
        · have heq : z.2 0 = z.2 1 := not_ne_iff.mp hn
          obtain ⟨U,hU,hno⟩ := no_tangent_double_near_diagonal hH hgood h0 h1 z.1 (z.2 0) ht
          have hU1 : U ∈ 𝓝 (z.1,z.2 1) := by simpa only [heq] using hU
          filter_upwards [(continuous_configEval 0).continuousAt.preimage_mem_nhds hU,
            (continuous_configEval 1).continuousAt.preimage_mem_nhds hU1] with q hq0 hq1
          intro hq
          exact (hno q.1 (q.2 0) (q.2 1) hq0 hq1 hq.2.1 hq.2.2.1) hq.2.2.2
      · filter_upwards [(isClosed_eq (continuous_configDet hH a 0 1) continuous_const).isOpen_compl.mem_nhds hd]
          with q hq
        exact fun h => hq h.2.2.2
    · filter_upwards [(isClosed_eq (continuous_configPosition hH a 0)
        (continuous_configPosition hH a 1)).isOpen_compl.mem_nhds he] with q hq
      exact fun h => hq h.2.2.1
  · filter_upwards [(isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds ht] with q hq
    exact fun h => hq h.1

/-- RIII closedness is proved across partial and full diagonals. A repeated
regular branch is locally injective; a repeated cusp forces the full diagonal,
where the actual second-derivative/Rolle exclusion applies. -/
theorem isClosed_riiiPoints
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1) :
    IsClosed (riiiPoints H a) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro z hz
  by_cases ht : z.1 ∈ Icc (0 : ℝ) 1
  · by_cases he : ∀ i, planeFamily H a z.1 (z.2 i) = planeFamily H a z.1 (z.2 0)
    · by_cases hi : Injective z.2
      · exact (hz ⟨ht,hi,he⟩).elim
      · simp only [Injective] at hi
        push_neg at hi
        obtain ⟨i,j,hij,hne⟩ := hi
        by_cases hv : circleVelocity H a z.1 (z.2 i) = 0
        · have hall : ∀ k, z.2 k = z.2 i := by
            intro k
            by_contra hk
            exact double_velocity_ne_zero_on_Icc hH hgood h0 h1 z.1 ht (z.2 i) (z.2 k)
              (Ne.symm hk) ((he i).trans (he k).symm) hv
          obtain ⟨U,hU,hno⟩ := no_triple_near_diagonal hH hgood h0 h1 z.1 (z.2 i) ht
          have hUk (k : Fin 3) : U ∈ 𝓝 (z.1,z.2 k) := by simpa only [hall k] using hU
          filter_upwards [(continuous_configEval 0).continuousAt.preimage_mem_nhds (hUk 0),
            (continuous_configEval 1).continuousAt.preimage_mem_nhds (hUk 1),
            (continuous_configEval 2).continuousAt.preimage_mem_nhds (hUk 2)] with q hq0 hq1 hq2
          intro hq
          exact hno q.1 (q.2 0) (q.2 1) (q.2 2) hq0 hq1 hq2
            (hq.2.1.ne (by decide)) (hq.2.1.ne (by decide)) (hq.2.1.ne (by decide))
            (hq.2.2 1).symm (hq.2.2 2).symm
        · obtain ⟨U,hU,hlocal⟩ := local_injective_of_velocity_ne_zero hH a z.1 (z.2 i) hv
          have hUj : U ∈ 𝓝 (z.1,z.2 j) := by simpa only [hij] using hU
          filter_upwards [(continuous_configEval i).continuousAt.preimage_mem_nhds hU,
            (continuous_configEval j).continuousAt.preimage_mem_nhds hUj] with q hqi hqj
          intro hq
          exact hne (hq.2.1 (hlocal q.1 (q.2 i) (q.2 j) hqi hqj
            ((hq.2.2 i).trans (hq.2.2 j).symm)))
    · obtain ⟨i,hi⟩ := not_forall.mp he
      filter_upwards [(isClosed_eq (continuous_configPosition hH a i)
        (continuous_configPosition hH a 0)).isOpen_compl.mem_nhds hi] with q hq
      exact fun h => hq (h.2.2 i)
  · filter_upwards [(isClosed_Icc.preimage continuous_fst).isOpen_compl.mem_nhds ht] with q hq
    exact fun h => hq h.1

/-- Every closed actual event set in the bounded time strip is compact. -/
theorem isCompact_criticalSet {n : ℕ} {S : Set (CircleConfig n)} (hS : IsClosed S)
    (ht : ∀ z ∈ S, z.1 ∈ Icc (0 : ℝ) 1) : IsCompact S :=
  (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set (Fin n → Circle)))).of_isClosed_subset
    hS (fun z hz => ⟨ht z hz, mem_univ _⟩)

theorem isCompact_riPoints
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) :
    IsCompact (riPoints H a) := isCompact_criticalSet (isClosed_riPoints hH a) (fun _ h => h.1)

theorem isCompact_riiPoints
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1) :
    IsCompact (riiPoints H a) := isCompact_criticalSet (isClosed_riiPoints hH hgood h0 h1) (fun _ h => h.1)

theorem isCompact_riiiPoints
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1) :
    IsCompact (riiiPoints H a) := isCompact_criticalSet (isClosed_riiiPoints hH hgood h0 h1) (fun _ h => h.1)


/-- All actual RI events are interior, because both endpoint slices are regular. -/
theorem ri_time_interior {a : Param} (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    {z : CircleConfig 1} (hz : z ∈ riPoints H a) : z.1 ∈ Ioo (0 : ℝ) 1 :=
  interior_of_zero_velocity h0 h1 hz.1 hz.2

theorem rii_time_interior {a : Param} (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    {z : CircleConfig 2} (hz : z ∈ riiPoints H a) : z.1 ∈ Ioo (0 : ℝ) 1 := by
  have hn0 : z.1 ≠ 0 := by
    intro he
    exact h0.tangent_nonzero _ _ hz.2.1 (by simpa only [he] using hz.2.2.1)
      (by simpa only [he] using hz.2.2.2)
  have hn1 : z.1 ≠ 1 := by
    intro he
    exact h1.tangent_nonzero _ _ hz.2.1 (by simpa only [he] using hz.2.2.1)
      (by simpa only [he] using hz.2.2.2)
  exact ⟨lt_of_le_of_ne hz.1.1 (Ne.symm hn0),lt_of_le_of_ne hz.1.2 hn1⟩

theorem riii_time_interior {a : Param} (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    {z : CircleConfig 3} (hz : z ∈ riiiPoints H a) : z.1 ∈ Ioo (0 : ℝ) 1 := by
  have hn0 : z.1 ≠ 0 := by
    intro he
    exact h0.noTriple z.2 hz.2.1 (by simpa only [he] using hz.2.2)
  have hn1 : z.1 ≠ 1 := by
    intro he
    exact h1.noTriple z.2 hz.2.1 (by simpa only [he] using hz.2.2)
  exact ⟨lt_of_le_of_ne hz.1.1 (Ne.symm hn0),lt_of_le_of_ne hz.1.2 hn1⟩

/-- Actual angular covering map, with all source nodes kept explicitly. -/
def angleMap (n : ℕ) (x : AngleConfig n) : CircleConfig n :=
  (x.1,fun i => Circle.exp (x.2 i))

def angleBox (n : ℕ) : Set (AngleConfig n) :=
  {x | x.1 ∈ Icc (0 : ℝ) 1 ∧ ∀ i, x.2 i ∈ Icc (-Real.pi) Real.pi}

def angleReps {n : ℕ} (S : Set (CircleConfig n)) : Set (AngleConfig n) :=
  angleBox n ∩ angleMap n ⁻¹' S

theorem continuous_angleMap (n : ℕ) : Continuous (angleMap n) :=
  continuous_fst.prodMk (continuous_pi (fun i =>
    Circle.exp.continuous.comp ((continuous_apply i).comp continuous_snd)))

theorem isCompact_angleBox (n : ℕ) : IsCompact (angleBox n) :=
  isCompact_Icc.prod (isCompact_pi_infinite (fun _ : Fin n => isCompact_Icc))

theorem isCompact_angleReps {n : ℕ} {S : Set (CircleConfig n)} (hS : IsClosed S) :
    IsCompact (angleReps S) :=
  (isCompact_angleBox n).inter_right (hS.preimage (continuous_angleMap n))

/-- Every literal event admits representatives in the compact closed angle box. -/
theorem angleMap_image_angleReps {n : ℕ} (S : Set (CircleConfig n))
    (ht : ∀ z ∈ S, z.1 ∈ Icc (0 : ℝ) 1) : angleMap n '' angleReps S = S := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    exact hx.2
  · intro z hz
    let x : AngleConfig n := (z.1,fun i => Complex.arg (z.2 i))
    have he : angleMap n x = z := by
      apply Prod.ext
      · rfl
      · funext i
        exact Circle.exp_arg (z.2 i)
    refine ⟨x,⟨?_,?_⟩,he⟩
    · refine ⟨ht z hz,fun i => ?_⟩
      exact ⟨(Complex.neg_pi_lt_arg _).le,Complex.arg_le_pi _⟩
    · change angleMap n x ∈ S
      rwa [he]

/-- Closed actual critical sets are finite when their actual square angular
zero map has surjective derivative. Isolation is derived by the inverse
function theorem; it is not a separate input premise. -/
theorem finite_of_square_zeros {n : ℕ} {Y : Type*}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (S : Set (CircleConfig n)) (hS : IsClosed S)
    (ht : ∀ z ∈ S, z.1 ∈ Icc (0 : ℝ) 1)
    (F : AngleConfig n → Y) (hF : ContDiff ℝ ∞ F)
    (hdim : Module.finrank ℝ (AngleConfig n) = Module.finrank ℝ Y)
    (hzero : ∀ x, angleMap n x ∈ S → F x = 0)
    (hreg : ∀ x, angleMap n x ∈ S → Surjective (fderiv ℝ F x)) : S.Finite := by
  have hf : (angleReps S).Finite := by
    apply (isCompact_angleReps hS).finite
    apply isDiscrete_iff_forall_mem_exists_isOpen.mpr
    intro x hx
    have hinj : Injective (fderiv ℝ F x) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
        (f := (fderiv ℝ F x).toLinearMap)).mpr (hreg x hx.2)
    obtain ⟨U,hU,hi⟩ := exists_injOn_nhds_of_injective_fderiv hF hinj
    obtain ⟨V,hVU,hVo,hxV⟩ := mem_nhds_iff.mp hU
    refine ⟨V,hVo,?_⟩
    ext y
    constructor
    · intro hy
      apply mem_singleton_iff.mpr
      exact hi (hVU hy.1) (hVU hxV) ((hzero y hy.2.2).trans (hzero x hx.2).symm)
    · intro hy
      obtain rfl := mem_singleton_iff.mp hy
      exact ⟨hxV,hx⟩
  rw [← angleMap_image_angleReps S ht]
  exact hf.image (angleMap n)

private theorem ri_angle_zero
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param)
    {x : AngleConfig 1} (hx : angleMap 1 x ∈ riPoints H a) : test riTest H (a,x) = 0 := by
  change planeJet H 1 (a,(x.1,x.2 0)) = 0
  rw [← circleVelocity_exp hH a x.1 (x.2 0)]
  exact hx.2

private theorem rii_angle_zero
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param)
    {x : AngleConfig 2} (hx : angleMap 2 x ∈ riiPoints H a) : test riiTest H (a,x) = 0 := by
  apply Prod.ext
  · change planeJet H 0 (a,(x.1,x.2 0)) - planeJet H 0 (a,(x.1,x.2 1)) = 0
    rw [planeJet_zero,planeJet_zero]
    exact sub_eq_zero.mpr hx.2.2.1
  · change detPlane (planeJet H 1 (a,(x.1,x.2 0))) (planeJet H 1 (a,(x.1,x.2 1))) = 0
    rw [← circleVelocity_exp hH a x.1 (x.2 0),← circleVelocity_exp hH a x.1 (x.2 1)]
    exact hx.2.2.2

private theorem riii_angle_zero (a : Param)
    {x : AngleConfig 3} (hx : angleMap 3 x ∈ riiiPoints H a) : test tripleTest H (a,x) = 0 := by
  apply Prod.ext
  · change planeJet H 0 (a,(x.1,x.2 0)) - planeJet H 0 (a,(x.1,x.2 1)) = 0
    rw [planeJet_zero,planeJet_zero]
    exact sub_eq_zero.mpr (hx.2.2 1).symm
  · change planeJet H 0 (a,(x.1,x.2 0)) - planeJet H 0 (a,(x.1,x.2 2)) = 0
    rw [planeJet_zero,planeJet_zero]
    exact sub_eq_zero.mpr (hx.2.2 2).symm

/-- The literal actual RI point set is finite. -/
theorem finite_riPoints
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1) :
    (riPoints H a).Finite := by
  apply finite_of_square_zeros (riPoints H a) (isClosed_riPoints hH a) (fun _ h => h.1)
    (fun x => test riTest H (a,x))
    ((test_contDiff hH riTest riTest.contDiff).comp (contDiff_const.prodMk contDiff_id))
    (by norm_num [AngleConfig,Plane,Module.finrank_prod]) (fun _ hx => ri_angle_zero hH a hx)
  intro x hx
  exact hgood.base.ri_regular x
    ⟨ri_time_interior h0 h1 hx,fun _ _ _ => Subsingleton.elim _ _⟩ trivial (ri_angle_zero hH a hx)

/-- The literal actual tangential-double point set is finite, after diagonal closedness was proved. -/
theorem finite_riiPoints
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1) :
    (riiPoints H a).Finite := by
  apply finite_of_square_zeros (riiPoints H a) (isClosed_riiPoints hH hgood h0 h1) (fun _ h => h.1)
    (fun x => test riiTest H (a,x))
    ((test_contDiff hH riiTest riiTest_contDiff).comp (contDiff_const.prodMk contDiff_id))
    (by norm_num [AngleConfig,Plane,Module.finrank_prod]) (fun _ hx => rii_angle_zero hH a hx)
  intro x hx
  have hn : Circle.exp (x.2 0) ≠ Circle.exp (x.2 1) := hx.2.1
  have hi : Injective (fun i => Circle.exp (x.2 i)) := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all
  exact hgood.base.rii_regular_at_zero x ⟨rii_time_interior h0 h1 hx,hi⟩ (rii_angle_zero hH a hx)

/-- The literal actual triple-point set is finite, including exclusion of partial/full diagonal limits. -/
theorem finite_riiiPoints
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1) :
    (riiiPoints H a).Finite := by
  apply finite_of_square_zeros (riiiPoints H a) (isClosed_riiiPoints hH hgood h0 h1) (fun _ h => h.1)
    (fun x => test tripleTest H (a,x))
    ((test_contDiff hH tripleTest tripleTest.contDiff).comp (contDiff_const.prodMk contDiff_id))
    (by norm_num [AngleConfig,Plane,Module.finrank_prod]) (fun _ hx => riii_angle_zero a hx)
  intro x hx
  exact hgood.base.triple_regular x ⟨riii_time_interior h0 h1 hx,hx.2.1⟩ trivial (riii_angle_zero a hx)

/-- The literal set of times of any of the three actual critical-event types. -/
def criticalTimes (H : Homotopy) (a : Param) : Set ℝ :=
  Prod.fst '' riPoints H a ∪ (Prod.fst '' riiPoints H a ∪ Prod.fst '' riiiPoints H a)

theorem finite_criticalTimes
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1) :
    (criticalTimes H a).Finite :=
  ((finite_riPoints hH hgood h0 h1).image Prod.fst).union
    (((finite_riiPoints hH hgood h0 h1).image Prod.fst).union
      ((finite_riiiPoints hH hgood h0 h1).image Prod.fst))

theorem criticalTimes_mem_Ioo {a : Param} (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    {t : ℝ} (ht : t ∈ criticalTimes H a) : t ∈ Ioo (0 : ℝ) 1 := by
  rcases ht with h | h | h
  · obtain ⟨z,hz,rfl⟩ := h
    exact ri_time_interior h0 h1 hz
  · obtain ⟨z,hz,rfl⟩ := h
    exact rii_time_interior h0 h1 hz
  · obtain ⟨z,hz,rfl⟩ := h
    exact riii_time_interior h0 h1 hz

/-- At every noncritical time the actual planar slice has all three regular diagram properties. -/
theorem regularSlice_of_not_mem_criticalTimes {a : Param} {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ∉ criticalTimes H a) : RegularSlice H a t := by
  constructor
  · intro p hp
    exact hne (Or.inl ⟨(t,fun _ : Fin 1 => p),⟨ht,hp⟩,rfl⟩)
  · intro p q hpq he hd
    exact hne (Or.inr (Or.inl ⟨(t,![p,q]),⟨ht,hpq,he,hd⟩,rfl⟩))
  · intro nodes hi he
    exact hne (Or.inr (Or.inr ⟨(t,nodes),⟨ht,hi,he⟩,rfl⟩))

/-- A finite movie package whose event times are exactly the literal critical times.
The constructor below proves the finite fields from actual smoothness, genericity,
and regular endpoints; existence of this package is not an input hypothesis. -/
structure FinitePlanarMovie (H : Homotopy) (a : Param) where
  times : Finset ℝ
  times_exact : ∀ t, t ∈ times ↔ t ∈ criticalTimes H a
  ri_finite : (riPoints H a).Finite
  rii_finite : (riiPoints H a).Finite
  riii_finite : (riiiPoints H a).Finite
  times_interior : ∀ t ∈ times, t ∈ Ioo (0 : ℝ) 1

/-- Construct the finite event-time package from the actual analytic/topological hypotheses. -/
def finitePlanarMovie
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1) :
    FinitePlanarMovie H a := by
  classical
  let hf := finite_criticalTimes hH hgood h0 h1
  exact {
    times := hf.toFinset
    times_exact := fun t => hf.mem_toFinset
    ri_finite := finite_riPoints hH hgood h0 h1
    rii_finite := finite_riiPoints hH hgood h0 h1
    riii_finite := finite_riiiPoints hH hgood h0 h1
    times_interior := fun t ht => criticalTimes_mem_Ioo h0 h1 (hf.mem_toFinset.mp ht) }

/-- Event-free slices are actual differential immersions, derived from their true angular velocities. -/
theorem regularSlice_isDiffImmersion
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (hreg : RegularSlice H a t) (p : Circle) :
    IsDiffImmersionAt (𝓡 1) 𝓘(ℝ, Plane) (planeFamily H a t) p := by
  have hs : ContMDiff (𝓡 1) 𝓘(ℝ, Plane) ∞ (planeFamily H a t) :=
    (planeFamily_contMDiff hH a).comp (contMDiff_const.prodMk contMDiff_id)
  apply circle_isDiffImmersionAt_of_nonzero_angular_deriv hs
    (velocity := fun θ => planeJet H 1 (a,(t,θ)))
  · intro θ
    simpa only [Function.comp_def,planeJet_zero] using planeJet_hasDerivAt hH 0 a t θ
  · intro θ
    simpa only [circleVelocity_exp hH] using hreg.velocity_nonzero (Circle.exp θ)


private theorem plane_frame_linearIndependent {u v : Plane} (hd : detPlane u v ≠ 0) :
    LinearIndependent ℝ ![u,v] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [Fin.sum_univ_succ] at h0 h1
  have ha : c 0 * detPlane u v = 0 := by
    dsimp [detPlane]
    linear_combination v 1 * h0 - v 0 * h1
  have hb : c 1 * detPlane u v = 0 := by
    dsimp [detPlane]
    linear_combination u 0 * h1 - u 1 * h0
  fin_cases i
  · exact (mul_eq_zero.mp ha).resolve_right hd
  · exact (mul_eq_zero.mp hb).resolve_right hd

/-- The event-free actual slice satisfies the independent ProjectionDiagram regularity predicate. -/
theorem RegularSlice.projectionRegular {a : Param} {t : ℝ} (h : RegularSlice H a t) :
    ProjectionDiagram.Regular (planeFamily H a t) := by
  constructor
  · exact h.velocity_nonzero
  · intro c
    exact plane_frame_linearIndependent (h.tangent_nonzero c.val.1 c.val.2 c.property.1 c.property.2)
  · intro p q r hpq hpr
    by_cases he0 : p = q
    · exact Or.inl he0
    by_cases he1 : p = r
    · exact Or.inr (Or.inl he1)
    by_cases he2 : q = r
    · exact Or.inr (Or.inr he2)
    have hi : Injective (![p,q,r] : Fin 3 → Circle) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    apply False.elim
    apply h.noTriple ![p,q,r] hi
    intro i
    fin_cases i
    · rfl
    · exact hpq.symm
    · exact hpr.symm

theorem regularSlice_finite_double
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (h : RegularSlice H a t) :
    (orderedDouble (planeFamily H a t)).Finite :=
  h.projectionRegular.finite_double
    ((planeFamily_contMDiff hH a).comp (contMDiff_const.prodMk contMDiff_id))

theorem spaceSlice_contMDiff
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H) (a : Param) (t : ℝ) :
    ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (perturb H a t) := by
  have hb : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (fun z : Circle => H (t,z)) :=
    hH.comp (contMDiff_const.prodMk contMDiff_id)
  have he : ContMDiff (𝓡 1) 𝓘(ℝ, Space) ∞ (JetPerturbation.vectorEval a) :=
    JetPerturbation.vectorEval_contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ (fun _ : Circle => beta t) := contMDiff_const
  exact hb.add (hc.smul he)

/-- Construct the actual diagram of an event-free injective spatial slice;
the crossing choices are its actual third-coordinate order. -/
def diagramOfRegularSlice
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (h : RegularSlice H a t) (hi : Injective (perturb H a t)) : Diagram :=
  ProjectionDiagram.ofRegular (spaceSlice_contMDiff hH a t) hi h.projectionRegular

@[simp] theorem diagramOfRegularSlice_curve
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (h : RegularSlice H a t) (hi : Injective (perturb H a t)) :
    (diagramOfRegularSlice hH h hi).curve = planeFamily H a t := rfl

theorem diagramOfRegularSlice_compatibleHeight
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (h : RegularSlice H a t) (hi : Injective (perturb H a t)) :
    CompatibleHeight (diagramOfRegularSlice hH h hi) (fun p => perturb H a t p 2) :=
  ProjectionDiagram.ofRegular_compatibleHeight (spaceSlice_contMDiff hH a t) hi h.projectionRegular

theorem diagramOfRegularSlice_lift
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (h : RegularSlice H a t) (hi : Injective (perturb H a t)) :
    PlanarLift.lift (diagramOfRegularSlice hH h hi).curve (fun p => perturb H a t p 2) = perturb H a t :=
  ProjectionDiagram.ofRegular_lift (spaceSlice_contMDiff hH a t) hi h.projectionRegular

theorem exists_diagram_at_noncritical
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ∉ criticalTimes H a)
    (hi : Injective (perturb H a t)) :
    ∃ D : Diagram, D.curve = planeFamily H a t ∧
      CompatibleHeight D (fun p => perturb H a t p 2) ∧
      PlanarLift.lift D.curve (fun p => perturb H a t p 2) = perturb H a t := by
  let hr := regularSlice_of_not_mem_criticalTimes ht hne
  exact ⟨diagramOfRegularSlice hH hr hi,rfl,
    diagramOfRegularSlice_compatibleHeight hH hr hi,diagramOfRegularSlice_lift hH hr hi⟩

private theorem circleJet_zero (H : Homotopy) (a : Param) (t : ℝ) (p : Circle) :
    circleJet H a t p 0 = planeFamily H a t p := by
  simp [circleJet]
private theorem circleJet_one (H : Homotopy) (a : Param) (t : ℝ) (p : Circle) :
    circleJet H a t p 1 = circleVelocity H a t p := by
  simp only [circleJet,circleVelocity,iteratedDeriv_one]

private theorem ri_frame_single (H : Homotopy) (a : Param) (t : ℝ) (p : Circle) :
    riTest (circleFrame H a t (fun _ : Fin 1 => p)) = circleVelocity H a t p :=
  circleJet_one H a t p

private theorem rii_frame_pair (H : Homotopy) (a : Param) (t : ℝ) (p q : Circle) :
    riiTest (circleFrame H a t ![p,q]) =
      (planeFamily H a t p - planeFamily H a t q,
        detPlane (circleVelocity H a t p) (circleVelocity H a t q)) := by
  apply Prod.ext
  · change circleJet H a t p 0 - circleJet H a t q 0 = _
    rw [circleJet_zero,circleJet_zero]
  · change detPlane (circleJet H a t p 1) (circleJet H a t q 1) = _
    rw [circleJet_one,circleJet_one]

private theorem triple_frame_nodes (H : Homotopy) (a : Param) (t : ℝ) (p : Fin 3 → Circle) :
    tripleTest (circleFrame H a t p) =
      (planeFamily H a t (p 0) - planeFamily H a t (p 1),
        planeFamily H a t (p 0) - planeFamily H a t (p 2)) := by
  apply Prod.ext
  · change circleJet H a t (p 0) 0 - circleJet H a t (p 1) 0 = _
    rw [circleJet_zero,circleJet_zero]
  · change circleJet H a t (p 0) 0 - circleJet H a t (p 2) 0 = _
    rw [circleJet_zero,circleJet_zero]

private theorem block_frame_append {m n : ℕ} {Y Z : Type*}
    (T : JetData m → Y) (U : JetData n → Z) (H : Homotopy) (a : Param) (t : ℝ)
    (p : Fin m → Circle) (q : Fin n → Circle) :
    blockTest T U (circleFrame H a t (Fin.append p q)) =
      (T (circleFrame H a t p),U (circleFrame H a t q)) := by
  have hl : leftBlock m n (circleFrame H a t (Fin.append p q)) = circleFrame H a t p := by
    ext i k j
    change circleJet H a t (Fin.append p q (i.castAdd n)) k.val j = _
    rw [Fin.append_left]
    rfl
  have hr : rightBlock m n (circleFrame H a t (Fin.append p q)) = circleFrame H a t q := by
    ext i k j
    change circleJet H a t (Fin.append p q (Fin.natAdd m i)) k.val j = _
    rw [Fin.append_right]
    rfl
  change (T (leftBlock m n _),U (rightBlock m n _)) = _
  rw [hl,hr]

private theorem no_disjoint_block {m n : ℕ} {Y Z : Type*} [Zero Y] [Zero Z]
    (T : JetData m → Y) (U : JetData n → Z) (H : Homotopy) (a : Param) (t : ℝ)
    (hno : ∀ nodes : Fin (m+n) → Circle, Injective nodes → blockTest T U (circleFrame H a t nodes) ≠ 0)
    (p : Fin m → Circle) (q : Fin n → Circle) (hp : Injective p) (hq : Injective q)
    (hd : ∀ i j, p i ≠ q j) (hT : T (circleFrame H a t p) = 0) (hU : U (circleFrame H a t q) = 0) : False := by
  have hi : Injective (Fin.append p q) := Fin.append_injective_iff.mpr ⟨hp,hq,hd⟩
  apply hno (Fin.append p q) hi
  rw [block_frame_append,hT,hU]
  rfl

local instance : DecidableEq Circle := Classical.decEq Circle

private theorem triple_nodes {a : Param} {t : ℝ} {S : Finset Circle} (hS : TripleEvent H a t S) :
    ∃ p : Fin 3 → Circle, Injective p ∧ (∀ i, p i ∈ S) ∧ tripleTest (circleFrame H a t p) = 0 := by
  classical
  obtain ⟨hcard,y,hy⟩ := hS
  have hc : Fintype.card ↥S = 3 := by simpa using hcard
  let e : ↥S ≃ Fin 3 := Fintype.equivFinOfCardEq hc
  let p : Fin 3 → Circle := fun i => (e.symm i).val
  have hi : Injective p := by
    intro i j hij
    apply e.symm.injective
    exact Subtype.ext hij
  refine ⟨p,hi,fun i => (e.symm i).property,?_⟩
  rw [triple_frame_nodes,hy _ (e.symm 0).property,hy _ (e.symm 1).property,hy _ (e.symm 2).property]
  simp

private theorem tangency_nodes {a : Param} {t : ℝ} {S : Finset Circle} (hS : TangencyEvent H a t S) :
    ∃ p : Fin 2 → Circle, Injective p ∧ (∀ i, p i ∈ S) ∧ riiTest (circleFrame H a t p) = 0 := by
  classical
  obtain ⟨p,q,hpq,rfl,hv,hd⟩ := hS
  refine ⟨![p,q],?_,?_,?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> simp
  · rw [rii_frame_pair]
    exact Prod.ext (sub_eq_zero.mpr hv) hd

private theorem cross_ne_of_disjoint {m n : ℕ} {S T : Finset Circle}
    (hd : Disjoint S T) {p : Fin m → Circle} {q : Fin n → Circle}
    (hp : ∀ i, p i ∈ S) (hq : ∀ j, q j ∈ T) : ∀ i j, p i ≠ q j := by
  intro i j he
  exact Finset.disjoint_left.mp hd (hp i) (by rw [he]; exact hq j)

/-- There is at most one actual cusp source point at an interior time. -/
theorem cusps_equal
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {p q : Circle} (hp : CuspEvent H a t p) (hq : CuspEvent H a t q) : p = q := by
  by_contra hn
  exact no_disjoint_block riTest riTest H a t (hgood.ri_ri_circle hH t ht)
    (fun _ : Fin 1 => p) (fun _ : Fin 1 => q)
    (fun _ _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)
    (fun _ _ => hn) ((ri_frame_single H a t p).trans hp) ((ri_frame_single H a t q).trans hq)

/-- An actual cusp and an actual tangency cannot occur at the same interior time. -/
theorem cusp_tangency_impossible
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {p : Circle} {S : Finset Circle} (hp : CuspEvent H a t p) (hS : TangencyEvent H a t S) : False := by
  have hnot : p ∉ S := by
    obtain ⟨q,r,hqr,rfl,hv,hd⟩ := hS
    exact cusp_not_mem_double hH hgood.base t ht hqr hv hp
  obtain ⟨q,hiq,hmq,hq⟩ := tangency_nodes hS
  exact no_disjoint_block riTest riiTest H a t (hgood.ri_rii_circle hH t ht)
    (fun _ : Fin 1 => p) q (fun _ _ _ => Subsingleton.elim _ _) hiq
    (fun _ j he => hnot (by rw [he]; exact hmq j)) ((ri_frame_single H a t p).trans hp) hq

/-- An actual cusp and an actual triple cannot occur at the same interior time. -/
theorem cusp_triple_impossible
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {p : Circle} {S : Finset Circle} (hp : CuspEvent H a t p) (hS : TripleEvent H a t S) : False := by
  have hnot := cusp_not_mem_triple hH hgood.base t ht hS hp
  obtain ⟨q,hiq,hmq,hq⟩ := triple_nodes hS
  exact no_disjoint_block riTest tripleTest H a t (hgood.ri_triple_circle hH t ht)
    (fun _ : Fin 1 => p) q (fun _ _ _ => Subsingleton.elim _ _) hiq
    (fun _ j he => hnot (by rw [he]; exact hmq j)) ((ri_frame_single H a t p).trans hp) hq

/-- Tangencies at one interior time agree as one unordered source pair. -/
theorem tangencies_equal
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {S T : Finset Circle} (hS : TangencyEvent H a t S) (hT : TangencyEvent H a t T) : S = T := by
  classical
  by_cases hi : (S ∩ T).Nonempty
  · exact overlapping_tangencies_eq hH hgood.base t ht hS hT hi
  have hd : Disjoint S T := Finset.disjoint_left.mpr
    (fun x hx hx' => hi ⟨x,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩)
  obtain ⟨p,hip,hmp,hp⟩ := tangency_nodes hS
  obtain ⟨q,hiq,hmq,hq⟩ := tangency_nodes hT
  exact (no_disjoint_block riiTest riiTest H a t (hgood.rii_rii_circle hH t ht)
    p q hip hiq (cross_ne_of_disjoint hd hmp hmq) hp hq).elim

/-- Tangency and triple event types cannot coexist at an interior time. -/
theorem tangency_triple_impossible
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {S T : Finset Circle} (hS : TangencyEvent H a t S) (hT : TripleEvent H a t T) : False := by
  have hd := tangency_triple_disjoint hH hgood.base t ht hS hT
  obtain ⟨p,hip,hmp,hp⟩ := tangency_nodes hS
  obtain ⟨q,hiq,hmq,hq⟩ := triple_nodes hT
  exact no_disjoint_block riiTest tripleTest H a t (hgood.rii_triple_circle hH t ht)
    p q hip hiq (cross_ne_of_disjoint hd hmp hmq) hp hq

/-- Triples at one interior time agree as one unordered source triple. -/
theorem triples_equal
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {S T : Finset Circle} (hS : TripleEvent H a t S) (hT : TripleEvent H a t T) : S = T := by
  classical
  by_cases hi : (S ∩ T).Nonempty
  · exact overlapping_triples_eq hgood.base t ht hS hT hi
  have hd : Disjoint S T := Finset.disjoint_left.mpr
    (fun x hx hx' => hi ⟨x,Finset.mem_inter.mpr ⟨hx,hx'⟩⟩)
  obtain ⟨p,hip,hmp,hp⟩ := triple_nodes hS
  obtain ⟨q,hiq,hmq,hq⟩ := triple_nodes hT
  exact (no_disjoint_block tripleTest tripleTest H a t (hgood.triple_triple_circle hH t ht)
    p q hip hiq (cross_ne_of_disjoint hd hmp hmq) hp hq).elim

/-- An observational event support, not a diagram move or a new free generator. -/
inductive CriticalSupport where
  | cusp (p : Circle)
  | tangency (S : Finset Circle)
  | triple (S : Finset Circle)

def IsCriticalSupport (H : Homotopy) (a : Param) (t : ℝ) : CriticalSupport → Prop
  | .cusp p => CuspEvent H a t p
  | .tangency S => TangencyEvent H a t S
  | .triple S => TripleEvent H a t S

/-- There is at most one actual unordered event of any of the three types at an interior time. -/
theorem criticalSupport_unique
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1)
    {e f : CriticalSupport} (he : IsCriticalSupport H a t e) (hf : IsCriticalSupport H a t f) : e = f := by
  cases e with
  | cusp p =>
    cases f with
    | cusp q => exact congrArg CriticalSupport.cusp (cusps_equal hH hgood t ht he hf)
    | tangency T => exact (cusp_tangency_impossible hH hgood t ht he hf).elim
    | triple T => exact (cusp_triple_impossible hH hgood t ht he hf).elim
  | tangency S =>
    cases f with
    | cusp q => exact (cusp_tangency_impossible hH hgood t ht hf he).elim
    | tangency T => exact congrArg CriticalSupport.tangency (tangencies_equal hH hgood t ht he hf)
    | triple T => exact (tangency_triple_impossible hH hgood t ht he hf).elim
  | triple S =>
    cases f with
    | cusp q => exact (cusp_triple_impossible hH hgood t ht hf he).elim
    | tangency T => exact (tangency_triple_impossible hH hgood t ht hf he).elim
    | triple T => exact congrArg CriticalSupport.triple (triples_equal hH hgood t ht he hf)

/-- Every literal critical time has an actual event support. -/
theorem exists_criticalSupport_of_mem {a : Param} {t : ℝ} (ht : t ∈ criticalTimes H a) :
    ∃ e : CriticalSupport, IsCriticalSupport H a t e := by
  classical
  rcases ht with h | h | h
  · obtain ⟨z,hz,rfl⟩ := h
    exact ⟨.cusp (z.2 0),hz.2⟩
  · obtain ⟨z,hz,rfl⟩ := h
    exact ⟨.tangency {z.2 0,z.2 1},z.2 0,z.2 1,hz.2.1,rfl,hz.2.2⟩
  · obtain ⟨z,hz,rfl⟩ := h
    let S : Finset Circle := Finset.univ.image z.2
    have hc : S.card = 3 := by
      rw [Finset.card_image_of_injective _ hz.2.1]
      simp
    refine ⟨.triple S,hc,planeFamily H a z.1 (z.2 0),?_⟩
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact hz.2.2 i

/-- Each actual critical time has exactly one RI/RII/RIII event, with pairs and
triples identified only by their actual unordered source supports. -/
theorem existsUnique_criticalSupport
    (hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞ H)
    {a : Param} (hgood : GoodSeparated H a) (h0 : RegularSlice H a 0) (h1 : RegularSlice H a 1)
    {t : ℝ} (ht : t ∈ criticalTimes H a) : ∃! e, IsCriticalSupport H a t e := by
  obtain ⟨e,he⟩ := exists_criticalSupport_of_mem ht
  exact ⟨e,he,fun f hf => criticalSupport_unique hH hgood t (criticalTimes_mem_Ioo h0 h1 ht) hf he⟩

end KnotHolonomy.Unknotting.DiagramEquivalence.PlanarMovieFiniteness





