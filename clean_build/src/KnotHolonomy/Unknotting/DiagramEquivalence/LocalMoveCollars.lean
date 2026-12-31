import KnotHolonomy.Unknotting.DiagramEquivalence.CuspBlowup
import KnotHolonomy.Unknotting.DiagramEquivalence.helperArcGluing
import KnotHolonomy.Unknotting.DiagramEquivalence.DiagramLocalConstancy

/-!
# Constructed local collars and their stability

A finite family of local smooth arc models is glued into the whole source
circle by an explicit cutoff. The construction works with any finite
dimensional real parameter space, equals each local model on its inner core,
and equals the original curve outside fixed compact collars. At any parameter
where it agrees with an actual Diagram, nearby genuine diagrams and their
FreeEquiv relation are constructed, rather than assumed.

A separate compactness lemma obtains the absence of extra strands near an
isolated image fibre from the exact fibre at the base parameter.

These results provide gluing and stability tools. They do not assert that an
arbitrary Reidemeister singularity has already been converted into the fixed
templates of DiagramMoves.
-/

noncomputable section
open Set Filter Topology Function
open scoped Manifold ContDiff

namespace KnotHolonomy.Unknotting.DiagramEquivalence.LocalMoveCollars

open Reidemeister
attribute [local instance] Classical.propDecidable

section Gluing

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {n : ℕ}

/-- Explicit zero extension of a local correction with a general parameter. -/
def extend (a : SourceArc) (f : P × ℝ → E) (q : P × Circle) : E :=
  if q.2 ∈ a.chart.target then f (q.1, a.chart.symm q.2) else 0

@[simp] theorem extend_chart (a : SourceArc) (f : P × ℝ → E)
    (p : P) (s : ℝ) (hs : s ∈ a.chart.source) :
    extend a f (p, a.chart s) = f (p, s) := by
  simp only [extend, a.chart.map_source hs, ite_true, a.chart.left_inv hs]

theorem extend_off_core (a : SourceArc) (f : P × ℝ → E)
    (hzero : ∀ p s, 2 ≤ |s| → f (p, s) = 0)
    (p : P) (x : Circle) (hx : x ∉ a.compactCore) :
    extend a f (p, x) = 0 := by
  by_cases hxt : x ∈ a.chart.target
  · simp only [extend, hxt, ite_true]
    apply hzero
    by_contra hbound
    have hs : a.chart.symm x ∈ Icc (-2 : ℝ) 2 :=
      abs_le.mp (le_of_lt (lt_of_not_ge hbound))
    exact hx ⟨a.chart.symm x, hs, a.chart.right_inv hxt⟩
  · simp only [extend, hxt, ite_false]

theorem extend_contMDiff (a : SourceArc) (f : P × ℝ → E)
    (hf : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ f
      ((univ : Set P) ×ˢ a.chart.source))
    (hzero : ∀ p s, 2 ≤ |s| → f (p, s) = 0) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ (extend a f) := by
  intro q
  by_cases hx : q.2 ∈ a.chart.target
  · have hinv : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℝ) ∞ a.chart.symm q.2 :=
      a.inverse_smooth.contMDiffAt (a.chart.open_target.mem_nhds hx)
    have hpair : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 1))
        (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : P × Circle => (z.1, a.chart.symm z.2)) q :=
      contMDiffAt_fst.prodMk (hinv.comp q contMDiffAt_snd)
    have hlocal : ContMDiffAt (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞
        (fun z : P × Circle => f (z.1, a.chart.symm z.2)) q :=
      (hf.contMDiffAt ((isOpen_univ.prod a.chart.open_source).mem_nhds
        ⟨mem_univ _, a.chart.map_target hx⟩)).comp q hpair
    apply hlocal.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      (a.chart.open_target.mem_nhds hx)] with z hz
    exact ite_eq_left hz
  · have hc : q.2 ∉ a.compactCore := fun h => hx (a.compactCore_subset_target h)
    apply contMDiffAt_const.congr_of_eventuallyEq
    filter_upwards [continuous_snd.continuousAt.eventually
      (a.compactCore_isCompact.isClosed.isOpen_compl.mem_nhds hc)] with z hz
    exact extend_off_core a f hzero z.1 z.2 hz

/-- A correction which agrees with the requested replacement on the inner core. -/
def correction (a : SourceArc) (base : Circle → E) (model : P × ℝ → E)
    (q : P × ℝ) : E :=
  cutoff q.2 • (model q - base (a.chart q.2))

theorem correction_contMDiffOn (a : SourceArc) (base : Circle → E)
    (model : P × ℝ → E)
    (hb : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ base)
    (hm : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ model
      ((univ : Set P) ×ˢ a.chart.source)) :
    ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (correction a base model) ((univ : Set P) ×ˢ a.chart.source) := by
  have hc : ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) (𝓡 1) ∞
      (fun q : P × ℝ => a.chart q.2) ((univ : Set P) ×ˢ a.chart.source) :=
    a.smooth.comp contMDiff_snd.contMDiffOn (fun _ h => h.2)
  exact (cutoff_smooth.contMDiff.comp contMDiff_snd).contMDiffOn.smul
    (hm.sub (hb.comp_contMDiffOn hc))

theorem correction_zero (a : SourceArc) (base : Circle → E)
    (model : P × ℝ → E) (p : P) (s : ℝ) (hs : 2 ≤ |s|) :
    correction a base model (p, s) = 0 := by
  simp only [correction, cutoff_zero (by linarith : 3 / 2 ≤ |s|), zero_smul]

/-- The actual global curve obtained by attaching the local models. -/
def glued (arcs : Fin n → SourceArc) (base : Circle → E)
    (model : Fin n → P × ℝ → E) (q : P × Circle) : E :=
  base q.2 + ∑ i, extend (arcs i) (correction (arcs i) base (model i)) q

theorem glued_contMDiff (arcs : Fin n → SourceArc) (base : Circle → E)
    (model : Fin n → P × ℝ → E)
    (hb : ContMDiff (𝓡 1) 𝓘(ℝ, E) ∞ base)
    (hm : ∀ i, ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞ (model i)
      ((univ : Set P) ×ˢ (arcs i).chart.source)) :
    ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞ (glued arcs base model) := by
  have hs (S : Finset (Fin n)) :
      ContMDiff (𝓘(ℝ, P).prod (𝓡 1)) 𝓘(ℝ, E) ∞
        (fun q : P × Circle => ∑ i ∈ S,
          extend (arcs i) (correction (arcs i) base (model i)) q) := by
    induction S using Finset.induction_on with
    | empty => simpa using (contMDiff_const (c := (0 : E)))
    | @insert i S hi ih =>
      convert (extend_contMDiff (arcs i) _ (correction_contMDiffOn _ _ _ hb (hm i))
        (correction_zero _ _ _)).add ih using 1
      funext q
      simp only [Finset.sum_insert hi, Pi.add_apply]
  exact (hb.comp contMDiff_snd).add (hs Finset.univ)

theorem glued_chart (arcs : Fin n → SourceArc) (base : Circle → E)
    (model : Fin n → P × ℝ → E)
    (hd : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target)
    (i : Fin n) (p : P) (s : ℝ) (hs : s ∈ (arcs i).chart.source) :
    glued arcs base model (p, (arcs i).chart s) =
      base ((arcs i).chart s) + cutoff s •
        (model i (p, s) - base ((arcs i).chart s)) := by
  unfold glued
  rw [Finset.sum_eq_single i]
  · rw [extend_chart _ _ _ _ hs]
    rfl
  · intro j _ hji
    have hx : (arcs i).chart s ∉ (arcs j).chart.target := by
      intro h
      exact Set.disjoint_left.mp (hd j i hji) h ((arcs i).chart.map_source hs)
    simp only [extend, hx, ite_false]
  · intro h
    exact False.elim (h (Finset.mem_univ i))

theorem glued_core (arcs : Fin n → SourceArc) (base : Circle → E)
    (model : Fin n → P × ℝ → E)
    (hd : ∀ i j, i ≠ j → Disjoint (arcs i).chart.target (arcs j).chart.target)
    (i : Fin n) (p : P) (s : ℝ) (hs : |s| ≤ 1) :
    glued arcs base model (p, (arcs i).chart s) = model i (p, s) := by
  have hsource : s ∈ (arcs i).chart.source := by
    rw [(arcs i).source_eq]
    have hh := abs_le.mp hs
    constructor <;> linarith [hh.1, hh.2]
  rw [glued_chart arcs base model hd i p s hsource, cutoff_one hs, one_smul]
  abel

theorem glued_off_cores (arcs : Fin n → SourceArc) (base : Circle → E)
    (model : Fin n → P × ℝ → E) (p : P) (x : Circle)
    (hx : ∀ i, x ∉ (arcs i).compactCore) :
    glued arcs base model (p, x) = base x := by
  have hz : ∑ i, extend (arcs i) (correction (arcs i) base (model i)) (p, x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    exact extend_off_core _ _ (correction_zero _ _ _) p x (hx i)
  simp only [glued, hz, add_zero]

theorem glued_base (arcs : Fin n → SourceArc) (base : Circle → E)
    (model : Fin n → P × ℝ → E) (p₀ : P)
    (hbase : ∀ i s, s ∈ (arcs i).chart.source →
      model i (p₀, s) = base ((arcs i).chart s)) (x : Circle) :
    glued arcs base model (p₀, x) = base x := by
  have hz : ∑ i, extend (arcs i) (correction (arcs i) base (model i)) (p₀, x) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hx : x ∈ (arcs i).chart.target
    · simp only [extend, hx, ite_true, correction,
        hbase i _ ((arcs i).chart.map_target hx), sub_self, smul_zero]
    · simp only [extend, hx, ite_false]
  simp only [glued, hz, add_zero]

end Gluing


section Stability

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {n : ℕ}

/-- Smooth local replacements agreeing with a genuine base diagram produce
genuine nearby diagrams in its FreeEquiv class. Regularity, all crossing
conditions, and the free equivalence are consequences, not inputs. -/
theorem exists_glued_diagrams (D : Diagram) (arcs : Fin n → SourceArc)
    (model : Fin n → P × ℝ → Plane) (p₀ : P)
    (hm : ∀ i, ContMDiffOn (𝓘(ℝ, P).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Plane) ∞ (model i)
      ((univ : Set P) ×ˢ (arcs i).chart.source))
    (hbase : ∀ i s, s ∈ (arcs i).chart.source →
      model i (p₀, s) = D.curve ((arcs i).chart s)) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, dist p p₀ < r →
      ∃ E : Diagram, FreeEquiv D E ∧
        (∀ x, E.curve x = glued arcs D.curve model (p, x)) ∧
        (∀ x, (∀ i, x ∉ (arcs i).compactCore) → E.curve x = D.curve x) := by
  have hF := glued_contMDiff arcs D.curve model D.smooth hm
  have hb := glued_base arcs D.curve model p₀ hbase
  obtain ⟨T⟩ := DiagramStability.exists_tracking D hF hb
  obtain ⟨r, hr, he⟩ := DiagramLocalConstancy.exists_radius_freeEquiv T hF hb
  refine ⟨r, hr, ?_⟩
  intro p hp
  obtain ⟨hp', he'⟩ := he p hp
  refine ⟨T.diagramAt hF p hp', he', fun _ => rfl, ?_⟩
  intro x hx
  exact glued_off_cores arcs D.curve model p x hx

end Stability

section Isolation

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Compactness separates all other strands uniformly in both movie parameter
and image position. Only the actual fibre at the base parameter is specified. -/
theorem exists_uniform_no_other_strands
    (F : P × Circle → E) (hF : Continuous F) (p₀ : P) (y₀ : E)
    (A : Set Circle) (hA : IsOpen A)
    (hfibre : ∀ x, F (p₀, x) = y₀ → x ∈ A) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, dist p p₀ < r → ∀ x,
      dist (F (p, x)) y₀ < r → x ∈ A := by
  have hc : IsCompact Aᶜ := hA.isClosed_compl.isCompact
  have hne : ∀ᶠ q : P × E in 𝓝 (p₀, y₀),
      ∀ x ∈ Aᶜ, F (q.1, x) ≠ q.2 := by
    apply hc.eventually_forall_of_forall_eventually
    intro x hx
    have hb : F (p₀, x) ≠ y₀ := fun he => hx (hfibre x he)
    have hleft : Continuous (fun q : (P × E) × Circle => F (q.1.1, q.2)) :=
      hF.comp ((continuous_fst.fst).prodMk continuous_snd)
    have hright : Continuous (fun q : (P × E) × Circle => q.1.2) :=
      continuous_fst.snd
    exact (hleft.continuousAt.ne_iff_eventually_ne hright.continuousAt).mp hb
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hne
  refine ⟨r, hr, ?_⟩
  intro p hp x hx
  by_contra hxa
  have hpq : (p, F (p, x)) ∈ Metric.ball (p₀, y₀) r := by
    simpa only [Metric.mem_ball, Prod.dist_eq] using max_lt hp hx
  exact hball hpq x hxa rfl

variable {n : ℕ}

/-- The finite union of the actual open source arcs is exactly 'covered'. -/
theorem covered_iff_mem_target (arcs : Fin n → SourceArc) (x : Circle) :
    covered arcs x ↔ ∃ i, x ∈ (arcs i).chart.target := by
  constructor
  · rintro ⟨i, s, hs, rfl⟩
    refine ⟨i, (arcs i).chart.map_source ?_⟩
    rwa [(arcs i).source_eq]
  · rintro ⟨i, hx⟩
    refine ⟨i, (arcs i).chart.symm x, ?_, (arcs i).chart.right_inv hx⟩
    rw [← (arcs i).source_eq]
    exact (arcs i).chart.map_target hx

theorem covered_isOpen (arcs : Fin n → SourceArc) :
    IsOpen {x | covered arcs x} := by
  have he : {x | covered arcs x} = ⋃ i, (arcs i).chart.target := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, covered_iff_mem_target]
  rw [he]
  exact isOpen_iUnion (fun i => (arcs i).chart.open_target)

/-- No-other-strands neighborhoods for the actual source arcs follow from
covering the critical fibre, without an extra neighboring-fibre hypothesis. -/
theorem exists_uniform_arc_isolation
    (F : P × Circle → E) (hF : Continuous F) (p₀ : P) (y₀ : E)
    (arcs : Fin n → SourceArc)
    (hfibre : ∀ x, F (p₀, x) = y₀ → covered arcs x) :
    ∃ r : ℝ, 0 < r ∧ ∀ p, dist p p₀ < r → ∀ x,
      dist (F (p, x)) y₀ < r → covered arcs x :=
  exists_uniform_no_other_strands F hF p₀ y₀ {x | covered arcs x}
    (covered_isOpen arcs) hfibre

end Isolation

section CollaredCusp

open CuspBlowup

/-- The uncut cubic normal fibre of the weighted cusp. -/
def cuspPolynomial (τ s : ℝ) : Plane := ![s^2, s^3 - τ*s]

theorem cuspPolynomial_contDiff :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => cuspPolynomial q.1 q.2) := by
  apply contDiff_pi.mpr
  intro i
  fin_cases i
  · exact contDiff_snd.pow 2
  · exact (contDiff_snd.pow 3).sub (contDiff_fst.mul contDiff_snd)

/-- The actual weighted cusp attached to the fixed cutoff template. The
construction has a common outer collar for every scale, including scale zero. -/
def collaredCusp (γ : ℝ × ℝ → Plane) (q : Variables) : Plane :=
  riTemplate q.2.1 0 q.2.2 +
    cutoff q.2.2 • (weightedFamily γ q - cuspPolynomial q.2.1 q.2.2)

theorem collaredCusp_contDiff {γ : ℝ × ℝ → Plane}
    (hγ : ContDiff ℝ ∞ γ) : ContDiff ℝ ∞ (collaredCusp γ) :=
  ((riTemplate_smooth 0).comp contDiff_snd).add
    ((cutoff_smooth.comp contDiff_snd.snd).smul
      ((weightedFamily_contDiff hγ).sub (cuspPolynomial_contDiff.comp contDiff_snd)))

@[simp] theorem collaredCusp_zero {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (τ s : ℝ) :
    collaredCusp γ (0, τ, s) = riTemplate τ 0 s := by
  simp only [collaredCusp, weightedFamily_zero hγ, cuspPolynomial, sub_self,
    smul_zero, add_zero]

theorem collaredCusp_core (γ : ℝ × ℝ → Plane) (δ τ s : ℝ) (hs : |s| ≤ 1) :
    collaredCusp γ (δ, τ, s) = weightedFamily γ (δ, τ, s) := by
  have he : riTemplate τ 0 s = cuspPolynomial τ s := by
    simp only [riTemplate, cuspPolynomial, cutoff_one hs, mul_one]
  rw [collaredCusp, cutoff_one hs, one_smul, he]
  abel

theorem collaredCusp_collar (γ : ℝ × ℝ → Plane) (δ τ s : ℝ) (hs : 3 / 2 ≤ |s|) :
    collaredCusp γ (δ, τ, s) = riTemplate τ 0 s := by
  simp only [collaredCusp, cutoff_zero hs, zero_smul, add_zero]

/-- Both event endpoints have one exact common outer collar, at every scale. -/
theorem collaredCusp_common_collar (γ : ℝ × ℝ → Plane)
    (δ ε τ σ s : ℝ) (hs : 3 / 2 ≤ |s|) :
    collaredCusp γ (δ, τ, s) = collaredCusp γ (ε, σ, s) := by
  rw [collaredCusp_collar _ _ _ _ hs, collaredCusp_collar _ _ _ _ hs]
  exact ri_collar τ σ 0 hs

/-- On its core the collared construction is exactly the rescaled original
curve, not merely a formal Taylor polynomial. Scale zero is excluded here. -/
theorem collaredCusp_core_division {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) (δ τ s : ℝ) (hδ : δ ≠ 0) (hs : |s| ≤ 1) :
    collaredCusp γ (δ, τ, s) =
      ![(γ (δ^2 * τ, δ*s) 0 - γ (δ^2 * τ, 0) 0) / δ^2,
        (γ (δ^2 * τ, δ*s) 1 - γ (δ^2 * τ, 0) 1) / δ^3] := by
  rw [collaredCusp_core γ δ τ s hs]
  exact weightedFamily_division hγ δ τ s hδ

/-- The model inserted into an actual fixed RI attachment. -/
def cuspModel (γ : ℝ × ℝ → Plane)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) (τ : ℝ) :
    Fin 1 → ℝ × ℝ → Plane :=
  fun _ q => e (collaredCusp γ (q.1, τ, q.2))

theorem cuspModel_smooth {γ : ℝ × ℝ → Plane} (hγ : NormalizedCusp γ)
    (e : Plane ≃ₘ⟮𝓘(ℝ, Plane), 𝓘(ℝ, Plane)⟯ Plane) (τ : ℝ) (i : Fin 1) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Plane) ∞ (cuspModel γ e τ i) :=
  e.contMDiff.comp ((collaredCusp_contDiff hγ.smooth).contMDiff.comp
    (contMDiff_fst.prodMk_space (contMDiff_const.prodMk_space contMDiff_snd)))

/-- An actual fixed RI move remains a free equivalence after inserting a
sufficiently small collared cusp perturbation at both endpoints. Both nearby
global Diagrams are constructed from smooth gluing and regular stability.

The input is a fixed RI attachment, not an arbitrary cusp movie. Constructing
such a common attachment from an arbitrary singular movie remains separate. -/
theorem exists_cusp_graft_freeEquiv {γ : ℝ × ℝ → Plane}
    (hγ : NormalizedCusp γ) {D E : Diagram} {b : Bool}
    (W : LocalTangleReplacement 1 (riTemplate beforeTime) (riTemplate afterTime)
      (riOver b) D E) :
    ∃ r : ℝ, 0 < r ∧ ∀ δ, |δ| < r →
      ∃ Dδ Eδ : Diagram, FreeEquiv Dδ Eδ ∧
        (∀ x, Dδ.curve x =
          glued W.arcs D.curve (cuspModel γ W.planeChart beforeTime) (δ, x)) ∧
        (∀ x, Eδ.curve x =
          glued W.arcs E.curve (cuspModel γ W.planeChart afterTime) (δ, x)) := by
  have hb : ∀ i s, s ∈ (W.arcs i).chart.source →
      cuspModel γ W.planeChart beforeTime i (0, s) = D.curve ((W.arcs i).chart s) := by
    intro i s hs
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [cuspModel, collaredCusp_zero hγ]
    exact (W.before_eq 0 s (by rwa [← (W.arcs 0).source_eq])).symm
  have ha : ∀ i s, s ∈ (W.arcs i).chart.source →
      cuspModel γ W.planeChart afterTime i (0, s) = E.curve ((W.arcs i).chart s) := by
    intro i s hs
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    rw [cuspModel, collaredCusp_zero hγ]
    exact (W.after_eq 0 s (by rwa [← (W.arcs 0).source_eq])).symm
  obtain ⟨rb, hrb, hDb⟩ := exists_glued_diagrams D W.arcs
    (cuspModel γ W.planeChart beforeTime) 0
    (fun i => (cuspModel_smooth hγ _ _ i).contMDiffOn) hb
  obtain ⟨ra, hra, hEa⟩ := exists_glued_diagrams E W.arcs
    (cuspModel γ W.planeChart afterTime) 0
    (fun i => (cuspModel_smooth hγ _ _ i).contMDiffOn) ha
  refine ⟨min rb ra, lt_min hrb hra, ?_⟩
  intro δ hδ
  have hdist : dist δ 0 < min rb ra := by simpa using hδ
  obtain ⟨Dδ, hDδ, hDbcurve, -⟩ := hDb δ (lt_of_lt_of_le hdist (min_le_left _ _))
  obtain ⟨Eδ, hEδ, hEacurve, -⟩ := hEa δ (lt_of_lt_of_le hdist (min_le_right _ _))
  have hmove : FreeEquiv D E := FreeStep.freeEquiv (FreeStep.ri ⟨b, ⟨W⟩⟩)
  exact ⟨Dδ, Eδ, hDδ.symm.trans (hmove.trans hEδ), hDbcurve, hEacurve⟩

end CollaredCusp
end KnotHolonomy.Unknotting.DiagramEquivalence.LocalMoveCollars



