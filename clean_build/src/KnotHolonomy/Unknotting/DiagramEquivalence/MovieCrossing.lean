import KnotHolonomy.Unknotting.DiagramEquivalence.GenericFiniteMovie
import KnotHolonomy.Unknotting.EndpointEmbedding
import KnotHolonomy.Unknotting.Crossing

noncomputable section
open Set Function Filter Topology Manifold
open scoped Manifold ContDiff
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Unknotting.DiagramEquivalence.MovieCrossing
open KnotType GenericFiniteMovie FinitePerturbation
local instance : Fact (Module.finrank ℝ SphereChart.E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- Lift an actual smooth R3 circle embedding through the fixed sphere chart. -/
def liftRepresentative (f : Circle → Space)
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f) : Representative :=
  TauCeti.SmoothEmbedding.ofIsSmoothEmbedding (SphereChart.embedding ∘ f)
    ⟨EndpointEmbedding.embedding_comp_isImmersion hf.isImmersion,
      SphereChart.embedding.isEmbedding.comp hf.isEmbedding⟩

@[simp] theorem liftRepresentative_apply (f : Circle → Space)
    (hf : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, Space) ∞ f) (x : Circle) :
    liftRepresentative f hf x = SphereChart.embedding (f x) := rfl

/-- The genuine sphere representative of a good movie slice. -/
def representative {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ∉ doubleEventTimes F) : Representative :=
  liftRepresentative (fun x => F (t, x)) (hF.embedding_of_not_event ht hne)

@[simp] theorem representative_apply {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (hne : t ∉ doubleEventTimes F) (x : Circle) :
    representative hF t ht hne x = SphereChart.embedding (F (t, x)) := rfl

/-- Every event admits an isolated closed window inside any prescribed open
interval around that event. The isolation is derived from finite actual times. -/
theorem exists_isolated_window {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F)
    {a c b : ℝ} (hac : a < c) (hcb : c < b) :
    ∃ ε : ℝ, 0 < ε ∧ a < c - ε ∧ c + ε < b ∧
      ∀ t ∈ Icc (c - ε) (c + ε), t ∈ doubleEventTimes F → t = c := by
  have hopen : IsOpen (Ioo a b ∩ (doubleEventTimes F \ {c})ᶜ) :=
    isOpen_Ioo.inter ((hF.finite_times.sdiff : (doubleEventTimes F \ {c}).Finite).isClosed.isOpen_compl)
  have hc : c ∈ Ioo a b ∩ (doubleEventTimes F \ {c})ᶜ := ⟨⟨hac, hcb⟩, by simp⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (hopen.mem_nhds hc)
  refine ⟨δ / 2, by positivity, ?_, ?_, ?_⟩
  · have hmem := hball (show c - δ / 2 ∈ Metric.ball c δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (by linarith)]; linarith)
    exact hmem.1.1
  · have hmem := hball (show c + δ / 2 ∈ Metric.ball c δ by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
    exact hmem.1.2
  · intro t ht hevent
    have hmem := hball (show t ∈ Metric.ball c δ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2])
    by_contra hne
    exact hmem.2 ⟨hevent, by simpa using hne⟩

/-- Joint smoothness provides the actual time derivative of any fixed branch. -/
theorem time_hasDerivAt {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F)
    (c : ℝ) (x : Circle) :
    HasDerivAt (fun t : ℝ => F (t, x)) (deriv (fun t : ℝ => F (t, x)) c) c :=
  (((hF.smooth.comp (contMDiff_id.prodMk contMDiff_const)).contDiff).differentiable (by simp) c).hasDerivAt

/-- Joint smoothness provides the actual derivative of an angular branch. -/
theorem angle_hasDerivAt {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F)
    (c θ : ℝ) :
    HasDerivAt (fun s : ℝ => F (c, Circle.exp s))
      (deriv (fun s : ℝ => F (c, Circle.exp s)) θ) θ :=
  (((hF.smooth.comp (contMDiff_const.prodMk contMDiff_circleExp)).contDiff).differentiable
    (by simp) θ).hasDerivAt

private theorem crossingFrame_independent {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v w₁ w₂ : E} (h : LinearIndependent ℝ ![v, w₁, -w₂]) {ε : ℝ} (hε : ε ≠ 0) :
    LinearIndependent ℝ ![w₁, w₂, ε • v] := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  intro g hg i
  have hc : ∑ j : Fin 3, (![ε * g 2, g 0, -g 1] : Fin 3 → ℝ) j •
      (![v, w₁, -w₂] : Fin 3 → E) j = 0 := by
    simp [Fin.sum_univ_succ, smul_smul] at hg ⊢
    convert hg using 1
    module
  have h0 := h _ hc 1
  have h1 := h _ hc 2
  have h2 := h _ hc 0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, neg_eq_zero] at h0 h1 h2
  have hg2 : g 2 = 0 := (mul_eq_zero.mp h2).resolve_left hε
  fin_cases i <;> assumption

/-- An isolated actual movie event gives the existing geometric crossing
homotopy, using its real derivatives and the fixed sphere chart. -/
theorem exists_crossingHomotopy_of_isolated_window
    {F : GenericHomotopy.Homotopy} (hF : FiniteCrossingMovie F)
    {c ε : ℝ} (hc : c ∈ doubleEventTimes F) (hε : 0 < ε)
    (hwindow : Icc (c - ε) (c + ε) ⊆ Icc (0 : ℝ) 1)
    (hisol : ∀ t ∈ Icc (c - ε) (c + ε), t ∈ doubleEventTimes F → t = c)
    (K L : Representative)
    (hK : ∀ x, K x = SphereChart.embedding (F (c - ε, x)))
    (hL : ∀ x, L x = SphereChart.embedding (F (c + ε, x))) :
    Nonempty (CrossingHomotopy K L) := by
  obtain ⟨p, q, hpq, heq, honly⟩ := hF.unique_event_pair c hc
  obtain ⟨α, hα⟩ := Circle.exp_surjective p
  obtain ⟨β, hβ⟩ := Circle.exp_surjective q
  have hcenter : c ∈ Icc (0 : ℝ) 1 := hwindow ⟨by linarith, by linarith⟩
  have htime (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      c + ε * t ∈ Icc (c - ε) (c + ε) := by
    constructor <;> nlinarith [ht.1, ht.2]
  let w₁ : Space := deriv (fun s : ℝ => F (c, Circle.exp s)) α
  let w₂ : Space := deriv (fun s : ℝ => F (c, Circle.exp s)) β
  let v₁ : Space := deriv (fun t : ℝ => F (t, p)) c
  let v₂ : Space := deriv (fun t : ℝ => F (t, q)) c
  have hshift (θ : ℝ) : HasDerivAt (fun s : ℝ => θ + s) (1 : ℝ) (0 : ℝ) := by
    simpa only [id_eq] using! (hasDerivAt_id (0 : ℝ)).const_add θ
  have hd₁ : HasDerivAt (fun s : ℝ => F (c, Circle.exp (α + s))) w₁ 0 := by
    simpa only [Function.comp_def, one_smul] using
      (angle_hasDerivAt hF c α).scomp_of_eq (0 : ℝ) (hshift α) (by simp)
  have hd₂ : HasDerivAt (fun s : ℝ => F (c, Circle.exp (β + s))) w₂ 0 := by
    simpa only [Function.comp_def, one_smul] using
      (angle_hasDerivAt hF c β).scomp_of_eq (0 : ℝ) (hshift β) (by simp)
  have haff : HasDerivAt (fun s : ℝ => c + ε * s) ε 0 := by
    simpa only [id_eq, mul_one] using!
      ((hasDerivAt_id (0 : ℝ)).const_mul ε).const_add c
  have ht₁ : HasDerivAt (fun t : ℝ => F (c + ε * t, p)) (ε • v₁) 0 := by
    simpa only [Function.comp_def] using (time_hasDerivAt hF c p).scomp_of_eq 0 haff (by simp)
  have ht₂ : HasDerivAt (fun t : ℝ => F (c + ε * t, q)) (ε • v₂) 0 := by
    simpa only [Function.comp_def] using (time_hasDerivAt hF c q).scomp_of_eq 0 haff (by simp)
  have hrel : deriv (fun t : ℝ => F (t, Circle.exp α) - F (t, Circle.exp β)) c = v₁ - v₂ := by
    simpa only [hα, hβ, Pi.sub_apply] using! ((time_hasDerivAt hF c p).sub (time_hasDerivAt hF c q)).deriv
  have hf : LinearIndependent ℝ ![v₁ - v₂, w₁, -w₂] := by
    have h := hF.frame_independent (c, α, β) hcenter
      (by simpa only [hα, hβ] using hpq)
      (by simpa only [anglePairDifference, hα, hβ] using sub_eq_zero.mpr heq)
    simpa only [eventFrame, hrel] using h
  have hframe := crossingFrame_independent hf (ne_of_gt hε)
  let T : Space →L[ℝ] AmbientFour :=
    fderiv ℝ (SphereChart.ambientMap SphereChart.northPole) (F (c, p))
  have hT : HasFDerivAt (SphereChart.ambientMap SphereChart.northPole) T (F (c, p)) :=
    ((SphereChart.ambientMap_contDiff SphereChart.northPole).differentiable (by simp) _).hasFDerivAt
  have htrans : LinearIndependent ℝ ![T w₁, T w₂, T (ε • v₁) - T (ε • v₂)] := by
    have h := SphereChart.ambientMap_fderiv_linearIndependent SphereChart.northPole
      (F (c, p)) hframe
    have hh : (fun i => fderiv ℝ (SphereChart.ambientMap SphereChart.northPole) (F (c, p))
        (![w₁, w₂, ε • (v₁ - v₂)] i)) =
        ![T w₁, T w₂, T (ε • v₁) - T (ε • v₂)] := by
      funext i
      fin_cases i <;> simp [T, smul_sub, map_sub]
    rwa [hh] at h
  let family : ℝ → Circle → S3 := fun t x => SphereChart.embedding (F (c + ε * t, x))
  have hmodel : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) 𝓘(ℝ, Space) ∞
      (fun z : ℝ × Circle => F (c + ε * z.1, z.2)) :=
    hF.smooth.comp ((contMDiff_const.add (contMDiff_const.mul contMDiff_fst)).prodMk contMDiff_snd)
  refine ⟨{ family := family
            smooth := SphereChart.embedding.contMDiff.comp hmodel
            source := ?_
            target := ?_
            regular := ?_
            injective_off_event := ?_
            first := p
            second := q
            distinct := hpq
            double_point := ?_
            only_double_pair := ?_
            firstCurve := fun s => Circle.exp (α + s)
            secondCurve := fun s => Circle.exp (β + s)
            firstCurve_smooth := contMDiff_circleExp.comp (contMDiff_const.add contMDiff_id)
            secondCurve_smooth := contMDiff_circleExp.comp (contMDiff_const.add contMDiff_id)
            firstCurve_zero := by simpa using hα
            secondCurve_zero := by simpa using hβ
            firstTangent := T w₁
            secondTangent := T w₂
            firstVelocity := T (ε • v₁)
            secondVelocity := T (ε • v₂)
            firstTangent_deriv := ?_
            secondTangent_deriv := ?_
            firstVelocity_deriv := ?_
            secondVelocity_deriv := ?_
            transverse := htrans }⟩
  · intro x
    simpa [family, sub_eq_add_neg] using (hK x).symm
  · intro x
    simpa [family] using (hL x).symm
  · intro t ht x
    exact (SphereChart.embedding.isImmersion.isDiffImmersionAt (by simp) _).comp
      (hF.regular (c + ε * t) (hwindow (htime t ht)) x)
  · intro t ht hne
    have hn : c + ε * t ∉ doubleEventTimes F := by
      intro he
      have he' := hisol _ (htime t ht) he
      have hmul : ε * t = 0 := by linarith
      exact hne ((mul_eq_zero.mp hmul).resolve_left (ne_of_gt hε))
    exact SphereChart.embedding.isEmbedding.injective.comp
      (hF.embedding_of_not_event (hwindow (htime t ht)) hn).isEmbedding.injective
  · simpa [family] using congrArg SphereChart.embedding heq
  · intro x y hxy hxy'
    apply honly x y hxy
    apply SphereChart.embedding.isEmbedding.injective
    simpa [family] using hxy'
  · simpa only [family, mul_zero, add_zero, Function.comp_def, SphereChart.ambientMap, SphereChart.embedding] using!
      hT.comp_hasDerivAt_of_eq 0 hd₁ (by simp [hα])
  · simpa only [family, mul_zero, add_zero, Function.comp_def, SphereChart.ambientMap, SphereChart.embedding] using!
      hT.comp_hasDerivAt_of_eq 0 hd₂ (by simpa [hβ] using heq)
  · exact hT.comp_hasDerivAt_of_eq 0 ht₁ (by simp)
  · exact hT.comp_hasDerivAt_of_eq 0 ht₂ (by simpa using heq)

end KnotHolonomy.Unknotting.DiagramEquivalence.MovieCrossing



