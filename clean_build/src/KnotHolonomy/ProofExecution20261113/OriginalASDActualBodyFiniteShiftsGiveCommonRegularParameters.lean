import KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyFiniteShiftsGiveItsPhysicalZeroChart
import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeSardBaire
import KnotHolonomy.ProofExecution20261113.OriginalASDRelativeGlobalRegularity

noncomputable section
open Set Function Filter
open scoped InnerProductSpace ContDiff _root_.Topology
set_option autoImplicit false
set_option Elab.async false

namespace KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyFiniteShiftsGiveCommonRegularParameters

universe u v w z

/-- Centered local Sard inner box on the original Banach body space `BD` using the exact same
finite shift `J = E.comp L`, coordinate split `coord : BD ≃L[ℝ] ((ell.comp B).ker × C)`,
kernel `K0 = Q.ker`, and right inverse `R`. -/
private theorem centered_finite_shift_sard_inner_box
    (BD : Type u) (X : Type v) (Y : Type w) (P : Type z)
    [NormedAddCommGroup BD] [NormedSpace ℝ BD] [CompleteSpace BD]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : BD × X → Y) (O : Set (BD × X))
    (hO : IsOpen O) (h0 : (0, 0) ∈ O) (hF : ContDiffOn ℝ ∞ F O) (hF0 : F (0, 0) = 0)
    (c : ℕ)
    (Q : X →L[ℝ] Y) (B : BD →L[ℝ] Y)
    (ell : Y →L[ℝ] EuclideanSpace ℝ (Fin c))
    (S : EuclideanSpace ℝ (Fin c) →L[ℝ] Y) (R : Y →L[ℝ] X)
    (E : P →L[ℝ] BD) (L : EuclideanSpace ℝ (Fin c) →L[ℝ] P)
    (hQ : Q.IsFredholm) (heQ : ell.comp Q = 0)
    (heS : ell.comp S = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c)))
    (hQR : Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell)
    (hR : ∀ y, R y ∈ Q.kerᗮ)
    (hJ : (ell.comp B).comp (E.comp L) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c)))
    (hDF : HasFDerivAt F (B.comp (ContinuousLinearMap.fst ℝ BD X) +
      Q.comp (ContinuousLinearMap.snd ℝ BD X)) (0, 0))
    (coord : BD ≃L[ℝ] ((ell.comp B).ker × EuclideanSpace ℝ (Fin c)))
    (hCoordSymm : ∀ q : (ell.comp B).ker × EuclideanSpace ℝ (Fin c),
      coord.symm q = (q.1 : BD) + (E.comp L) q.2) :
    ∃ (U Cap : Set (BD × X)) (V Bad : Set BD),
      IsOpen U ∧ (0, 0) ∈ U ∧ U ⊆ Cap ∧ Cap ⊆ O ∧
      IsOpen V ∧ Prod.fst '' Cap ⊆ V ∧
      Bad = {p ∈ V | ∃ x : X, (p, x) ∈ Cap ∧ F (p, x) = 0 ∧
        ¬ Function.Surjective (fderiv ℝ (fun x' : X => F (p, x')) x)} ∧
      Bad ⊆ V ∧ closure Bad ∩ V ⊆ Bad ∧ V ⊆ closure (V \ Bad) := by
  classical
  let C := EuclideanSpace ℝ (Fin c)
  let K := Q.ker
  let W := Q.kerᗮ
  let : CompleteSpace K := Q.isClosed_ker.isComplete.completeSpace_coe
  let : CompleteSpace W := Q.ker.isClosed_orthogonal.isComplete.completeSpace_coe
  obtain ⟨hfin, U₁, Vw, σ, hU₁, hVw, h0U₁, h0Vw, hσmap, hσ0, _hσ, hgraph, _hDσ, hh, hDh, hreg, H, hH⟩ :=
    OriginalASDRelativeNonlinearObstructionReduction.original_gauge_fixed_asd_equation_has_its_exact_local_finite_obstruction_graph
      X Y BD c Q B ell S R hQ heQ heS hQR hR F O hO h0 hF hF0 hDF
  let : FiniteDimensional ℝ K := hfin
  let h : BD × K → C := fun p => ell (F (p.1, (p.2 : X) + (σ p : X)))
  have hh0 : h (0, 0) = 0 := by simp [h, hσ0, hF0]
  have hzero (p : BD × K) (hp : p ∈ U₁) :
      F (p.1, (p.2 : X) + (σ p : X)) = 0 ↔ h p = 0 := by
    constructor
    · intro hz
      simp [h, hz]
    · intro hz
      have hHz := (H ⟨p, hp, hz⟩).property.2.2
      rw [hH] at hHz
      exact hHz
  let A := (ell.comp B).ker
  let : CompleteSpace A := (ell.comp B).isClosed_ker.isComplete.completeSpace_coe
  let t : ((A × K) × C) →L[ℝ] (BD × K) :=
    (coord.symm.toContinuousLinearMap.comp
      (((ContinuousLinearMap.fst ℝ A K).comp (ContinuousLinearMap.fst ℝ (A × K) C)).prod
        (ContinuousLinearMap.snd ℝ (A × K) C))).prod
      ((ContinuousLinearMap.snd ℝ A K).comp (ContinuousLinearMap.fst ℝ (A × K) C))
  have ht (q : (A × K) × C) : t q = (coord.symm (q.1.1, q.2), q.1.2) := rfl
  have hte (p : BD) (k : K) : t (((coord p).1, k), (coord p).2) = (p, k) := by
    rw [ht]
    change (coord.symm (coord p), k) = (p, k)
    rw [coord.symm_apply_apply]
  let g : (A × K) × C → C := fun q => h (t q)
  let Ω : Set ((A × K) × C) := t ⁻¹' U₁
  have hCoord0 : coord.symm ((0 : A), (0 : C)) = 0 := coord.symm.map_zero
  have hΩ : IsOpen Ω := hU₁.preimage t.continuous
  have ht0 : t (((0 : A), (0 : K)), (0 : C)) = (0, 0) := by rw [ht, hCoord0]
  have h0Ω : (((0 : A), (0 : K)), (0 : C)) ∈ Ω := by
    change t (((0 : A), (0 : K)), (0 : C)) ∈ U₁
    rw [ht0]
    exact h0U₁
  have hg : ContDiffOn ℝ ∞ g Ω := hh.comp t.contDiff.contDiffOn (fun _ hq => hq)
  have hg0 : g (((0 : A), (0 : K)), (0 : C)) = 0 := by
    change h (t (((0 : A), (0 : K)), (0 : C))) = 0
    rw [ht0]
    exact hh0
  have hDg : HasFDerivAt g
      ((ell.comp (B.comp (ContinuousLinearMap.fst ℝ BD K))).comp t)
      (((0 : A), (0 : K)), (0 : C)) :=
    (ht0 ▸ hDh).comp _ t.hasFDerivAt
  have hDC : (((ell.comp (B.comp (ContinuousLinearMap.fst ℝ BD K))).comp t).comp
      (ContinuousLinearMap.inr ℝ (A × K) C)) = ContinuousLinearMap.id ℝ C := by
    apply ContinuousLinearMap.ext
    intro q
    change ell (B (coord.symm (0, q))) = q
    rw [hCoordSymm]
    change ell (B ((0 : BD) + (E.comp L) q)) = q
    rw [zero_add]
    exact DFunLike.congr_fun hJ q
  obtain ⟨U₂, Vc, _η, hU₂, hVc, h0U₂, h0Vc, _hη0, _hηmap, _hη, hggraph, hgood⟩ :=
    OriginalASDRelativeSardBaire.original_relative_asd_finite_parameter_graph_has_dense_open_regularity_on_each_inner_box
      A K c g Ω _ hΩ h0Ω hg hg0 hDg hDC
  obtain ⟨P₀, Wk, hP₀, h0P₀, hWk, h0Wk, hPW⟩ := mem_nhds_prod_iff'.mp (hU₂.mem_nhds h0U₂)
  obtain ⟨r, hr, hrW⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hWk.mem_nhds h0Wk)
  let ballK : Set K := Metric.closedBall 0 r
  have hLK : IsCompact ballK := isCompact_closedBall _ _
  let good : Set (A × C) := {a ∈ P₀ ×ˢ Vc | ∀ k ∈ ballK, g ((a.1, k), a.2) = 0 →
    Function.Surjective ((fderiv ℝ g ((a.1, k), a.2)).comp
      ((ContinuousLinearMap.inl ℝ (A × K) C).comp (ContinuousLinearMap.inr ℝ A K)))}
  obtain ⟨hgoodOpen, hgoodDense⟩ := hgood P₀ Wk Vc ballK hP₀ hWk hVc hPW Subset.rfl hLK hrW
  let ex : (K × W) ≃L[ℝ] X := K.prodEquivOfIsTopCompl W K.isTopCompl_orthogonal
  let coords : BD × X → (A × C) × (K × W) := fun q => (coord q.1, ex.symm q.2)
  have hcoords : Continuous coords := by fun_prop
  let V : Set BD := coord ⁻¹' (P₀ ×ˢ Vc)
  let Cap : Set (BD × X) := coords ⁻¹' ((P₀ ×ˢ Vc) ×ˢ (ballK ×ˢ Vw))
  let U : Set (BD × X) := coords ⁻¹' ((P₀ ×ˢ Vc) ×ˢ (Metric.ball 0 r ×ˢ Vw))
  let Bad : Set BD := V \ coord ⁻¹' good
  have hCap (p : BD) (x : X) (hx : (p, x) ∈ Cap) :
      (p, (ex.symm x).1) ∈ U₁ := by
    have hh' := (hggraph ((coord p).1, (ex.symm x).1) (hPW ⟨hx.1.1, hrW hx.2.1⟩) (coord p).2 hx.1.2).1
    change t (((coord p).1, (ex.symm x).1), (coord p).2) ∈ U₁ at hh'
    rw [hte] at hh'
    exact hh'
  have hsplit (x : X) : ((ex.symm x).1 : X) + ((ex.symm x).2 : X) = x := ex.apply_symm_apply x
  have hCapO : Cap ⊆ O := by
    intro q hq
    have hh' := (hgraph (q.1, (ex.symm q.2).1) (hCap _ _ hq) (ex.symm q.2).2 hq.2.2).1
    simpa only [hsplit] using hh'
  have hder (p : BD) (x : X) (hx : (p, x) ∈ Cap) :
      (fderiv ℝ (fun k : K => h (p, k)) (ex.symm x).1) =
        (fderiv ℝ g (((coord p).1, (ex.symm x).1), (coord p).2)).comp
          ((ContinuousLinearMap.inl ℝ (A × K) C).comp (ContinuousLinearMap.inr ℝ A K)) := by
    let q : (A × K) × C := (((coord p).1, (ex.symm x).1), (coord p).2)
    have hq : q ∈ Ω := (hggraph _ (hPW ⟨hx.1.1, hrW hx.2.1⟩) _ hx.1.2).1
    have hgd := (hg.contDiffAt (hΩ.mem_nhds hq)).differentiableAt (by simp)
    have hdq : HasFDerivAt (fun k : K => (((coord p).1, k), (coord p).2))
        ((ContinuousLinearMap.inl ℝ (A × K) C).comp (ContinuousLinearMap.inr ℝ A K))
        (ex.symm x).1 := by
      convert (((hasFDerivAt_const (𝕜 := ℝ) (coord p).1 (ex.symm x).1).prodMk
        (hasFDerivAt_id (𝕜 := ℝ) (ex.symm x).1)).prodMk
        (hasFDerivAt_const (𝕜 := ℝ) (coord p).2 (ex.symm x).1)) using 1 <;> try rfl
    have hgd' : HasFDerivAt g (fderiv ℝ g q) (((coord p).1, (ex.symm x).1), (coord p).2) :=
      hgd.hasFDerivAt
    have hd := hgd'.comp (ex.symm x).1 hdq
    have hfn : (fun k : K => g (((coord p).1, k), (coord p).2)) = fun k : K => h (p, k) := by
      funext k
      change h (t (((coord p).1, k), (coord p).2)) = h (p, k)
      rw [hte]
    dsimp only [Function.comp_def] at hd
    rw [hfn] at hd
    exact hd.fderiv
  have hbadEq : Bad = {p ∈ V | ∃ x : X, (p, x) ∈ Cap ∧ F (p, x) = 0 ∧
      ¬ Function.Surjective (fderiv ℝ (fun x' : X => F (p, x')) x)} := by
    ext p
    constructor
    · rintro ⟨hp, hng⟩
      have hng' : ¬ ∀ k ∈ ballK, g (((coord p).1, k), (coord p).2) = 0 →
          Function.Surjective ((fderiv ℝ g (((coord p).1, k), (coord p).2)).comp
            ((ContinuousLinearMap.inl ℝ (A × K) C).comp (ContinuousLinearMap.inr ℝ A K))) :=
        fun hall => hng ⟨hp, hall⟩
      push Not at hng'
      obtain ⟨k, hk, hgz, hn⟩ := hng'
      have hpk : (p, k) ∈ U₁ := by
        have hh' := (hggraph ((coord p).1, k) (hPW ⟨hp.1, hrW hk⟩) (coord p).2 hp.2).1
        change t (((coord p).1, k), (coord p).2) ∈ U₁ at hh'
        rw [hte] at hh'
        exact hh'
      have hhz : h (p, k) = 0 := by
        change h (t (((coord p).1, k), (coord p).2)) = 0 at hgz
        rwa [hte] at hgz
      let x : X := (k : X) + (σ (p, k) : X)
      have hex : ex.symm x = (k, σ (p, k)) := by
        change ex.symm (ex (k, σ (p, k))) = _
        exact ex.symm_apply_apply _
      have hx : (p, x) ∈ Cap := by
        change coord p ∈ P₀ ×ˢ Vc ∧ ex.symm x ∈ ballK ×ˢ Vw
        rw [hex]
        exact ⟨hp, hk, hσmap hpk⟩
      refine ⟨hp, x, hx, (hzero (p, k) hpk).mpr hhz, ?_⟩
      intro hsurj
      have hs := (hreg (p, k) hpk).mp hsurj
      have hd := hder p x hx
      rw [hex] at hd
      rw [hd] at hs
      exact hn hs
    · rintro ⟨hp, x, hx, hFx, hn⟩
      refine ⟨hp, ?_⟩
      intro hgp
      let k : K := (ex.symm x).1
      let w : W := (ex.symm x).2
      have hw : w = σ (p, k) := (hgraph (p, k) (hCap _ _ hx) w hx.2.2).2.mp (by
        change F (p, (k : X) + (w : X)) - S (ell (F (p, (k : X) + (w : X)))) = 0
        rw [show (k : X) + (w : X) = x from hsplit x, hFx, map_zero, map_zero, sub_self])
      have hxσ : x = (k : X) + (σ (p, k) : X) := by
        rw [← hw]
        exact (hsplit x).symm
      have hgz : g (((coord p).1, k), (coord p).2) = 0 := by
        have hz := (hzero (p, k) (hCap _ _ hx)).mp (hxσ ▸ hFx)
        change h (t (((coord p).1, k), (coord p).2)) = 0
        rw [hte]
        exact hz
      have hs := hgp.2 k hx.2.1 hgz
      rw [← hder p x hx] at hs
      have hs' := (hreg (p, k) (hCap _ _ hx)).mpr hs
      rw [← hxσ] at hs'
      exact hn hs'
  have hv : IsOpen V := (hP₀.prod hVc).preimage coord.continuous
  have hpreGood : IsOpen (coord ⁻¹' good) := hgoodOpen.preimage coord.continuous
  refine ⟨U, Cap, V, Bad, ?_, ?_, ?_, hCapO, hv, ?_, hbadEq, fun _ hp => hp.1, ?_, ?_⟩
  · exact ((hP₀.prod hVc).prod (Metric.isOpen_ball.prod hVw)).preimage hcoords
  · change coord 0 ∈ P₀ ×ˢ Vc ∧ ex.symm 0 ∈ Metric.ball 0 r ×ˢ Vw
    rw [coord.map_zero, ex.symm.map_zero]
    exact ⟨⟨h0P₀, h0Vc⟩, Metric.mem_ball_self (x := (0 : K)) hr, h0Vw⟩
  · intro q hq
    exact ⟨hq.1, Metric.ball_subset_closedBall hq.2.1, hq.2.2⟩
  · rintro p ⟨q, hq, rfl⟩
    exact hq.1
  · intro p hp
    exact ⟨hp.2, (closure_minimal (fun _ hx => hx.2) hpreGood.isClosed_compl) hp.1⟩
  · intro p hp
    apply mem_closure_iff.mpr
    intro T hT hpT
    obtain ⟨a, haT, hag⟩ := mem_closure_iff.mp (hgoodDense hp)
      (coord.symm ⁻¹' T) (hT.preimage coord.symm.continuous)
      (by change coord.symm (coord p) ∈ T; rwa [coord.symm_apply_apply])
    refine ⟨coord.symm a, haT, ?_, ?_⟩
    · change coord (coord.symm a) ∈ P₀ ×ˢ Vc
      rw [coord.apply_symm_apply]
      exact hag.1
    · intro hbad
      apply hbad.2
      change coord (coord.symm a) ∈ good
      rw [coord.apply_symm_apply]
      exact hag

/-- Translate an arbitrary zero `z0 ∈ O` to the origin, apply the centered finite-shift Sard inner
box using the same coordinate split `coord`, and translate the inner box and bad projection back. -/
private theorem translated_finite_shift_sard_inner_box
    (BD : Type u) (X : Type v) (Y : Type w) (P : Type z)
    [NormedAddCommGroup BD] [NormedSpace ℝ BD] [CompleteSpace BD]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (F : BD × X → Y) (O : Set (BD × X)) (z0 : BD × X)
    (hO : IsOpen O) (hz0 : z0 ∈ O) (hF : ContDiffOn ℝ ∞ F O) (hFz0 : F z0 = 0)
    (c : ℕ)
    (Q : X →L[ℝ] Y) (B : BD →L[ℝ] Y)
    (ell : Y →L[ℝ] EuclideanSpace ℝ (Fin c))
    (S : EuclideanSpace ℝ (Fin c) →L[ℝ] Y) (R : Y →L[ℝ] X)
    (E : P →L[ℝ] BD) (L : EuclideanSpace ℝ (Fin c) →L[ℝ] P)
    (hQ : Q.IsFredholm) (heQ : ell.comp Q = 0)
    (heS : ell.comp S = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c)))
    (hQR : Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell)
    (hR : ∀ y, R y ∈ Q.kerᗮ)
    (hJ : (ell.comp B).comp (E.comp L) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin c)))
    (hDF : HasFDerivAt F (B.comp (ContinuousLinearMap.fst ℝ BD X) +
      Q.comp (ContinuousLinearMap.snd ℝ BD X)) z0)
    (coord : BD ≃L[ℝ] ((ell.comp B).ker × EuclideanSpace ℝ (Fin c)))
    (hCoordSymm : ∀ q : (ell.comp B).ker × EuclideanSpace ℝ (Fin c),
      coord.symm q = (q.1 : BD) + (E.comp L) q.2) :
    ∃ (U Cap : Set (BD × X)) (V Bad : Set BD),
      IsOpen U ∧ z0 ∈ U ∧ U ⊆ Cap ∧ Cap ⊆ O ∧
      IsOpen V ∧ Prod.fst '' Cap ⊆ V ∧
      Bad = {p ∈ V | ∃ x : X, (p, x) ∈ Cap ∧ F (p, x) = 0 ∧
        ¬ Function.Surjective (fderiv ℝ (fun x' : X => F (p, x')) x)} ∧
      Bad ⊆ V ∧ closure Bad ∩ V ⊆ Bad ∧ V ⊆ closure (V \ Bad) := by
  let F₀ : BD × X → Y := fun q => F (z0 + q)
  let O₀ : Set (BD × X) := (fun q => z0 + q) ⁻¹' O
  have hO₀ : IsOpen O₀ := hO.preimage (by fun_prop)
  have h0O₀ : (0, 0) ∈ O₀ := by
    change z0 + 0 ∈ O
    simpa using hz0
  have hF₀ : ContDiffOn ℝ ∞ F₀ O₀ :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn (fun _ hq => hq)
  have hF₀0 : F₀ (0, 0) = 0 := by
    change F (z0 + 0) = 0
    simpa using hFz0
  have hDF₀ : HasFDerivAt F₀ (B.comp (ContinuousLinearMap.fst ℝ BD X) +
      Q.comp (ContinuousLinearMap.snd ℝ BD X)) (0, 0) :=
    (hasFDerivAt_comp_add_left z0).mpr (by
      change HasFDerivAt F _ (z0 + 0)
      simpa using hDF)
  obtain ⟨U₀, Cap₀, V₀, Bad₀, hU₀, h0U₀, hUC₀, hCO₀, hV₀, hCV₀, hBad₀, hBV₀, hcl₀, hd₀⟩ :=
    centered_finite_shift_sard_inner_box BD X Y P F₀ O₀ hO₀ h0O₀ hF₀ hF₀0
      c Q B ell S R E L hQ heQ heS hQR hR hJ hDF₀ coord hCoordSymm
  let tr : (BD × X) ≃ₜ (BD × X) := (Homeomorph.addLeft z0).symm
  let tp : BD ≃ₜ BD := (Homeomorph.addLeft z0.1).symm
  let U : Set (BD × X) := tr ⁻¹' U₀
  let Cap : Set (BD × X) := tr ⁻¹' Cap₀
  let V : Set BD := tp ⁻¹' V₀
  let Bad : Set BD := tp ⁻¹' Bad₀
  have htr (q : BD × X) : tr q = (q.1 - z0.1, q.2 - z0.2) := by
    change (-z0.1 + q.1, -z0.2 + q.2) = _
    congr 1 <;> abel
  have htp (p : BD) : tp p = p - z0.1 := by
    change -z0.1 + p = p - z0.1
    abel
  have hshift (p : BD) (x : X) : z0 + (p, x) = (z0.1 + p, z0.2 + x) := rfl
  have hval (p : BD) (x : X) : F₀ (tp p, x - z0.2) = F (p, x) := by
    simp [F₀, htp, hshift]
  have hder (p : BD) (x : X) :
      fderiv ℝ (fun x' : X => F₀ (tp p, x')) (x - z0.2) =
        fderiv ℝ (fun x' : X => F (p, x')) x := by
    have hf : (fun x' : X => F₀ (tp p, x')) = fun x' : X => F (p, z0.2 + x') := by
      funext x'
      simp [F₀, htp, hshift]
    rw [hf]
    have hd := fderiv_comp_add_left (𝕜 := ℝ) (f := fun x' : X => F (p, x')) (x := x - z0.2) z0.2
    simpa using hd
  refine ⟨U, Cap, V, Bad, hU₀.preimage tr.continuous, ?_, fun _ hq => hUC₀ hq, ?_,
    hV₀.preimage tp.continuous, ?_, ?_, fun _ hp => hBV₀ hp, ?_, ?_⟩
  · change tr z0 ∈ U₀
    rw [htr]
    simpa only [sub_self] using h0U₀
  · intro q hq
    have hh := hCO₀ hq
    change z0 + tr q ∈ O at hh
    rw [htr, hshift] at hh
    simpa using hh
  · rintro p ⟨q, hq, rfl⟩
    exact hCV₀ ⟨tr q, hq, by simp [htr, htp]⟩
  · ext p
    change tp p ∈ Bad₀ ↔ _
    rw [hBad₀]
    constructor
    · rintro ⟨hp, x, hx, hFx, hn⟩
      refine ⟨hp, z0.2 + x, ?_, ?_, ?_⟩
      · change tr (p, z0.2 + x) ∈ Cap₀
        simpa [htr, htp] using hx
      · simpa [F₀, htp, hshift] using hFx
      · have hd := hder p (z0.2 + x)
        simp only [add_sub_cancel_left] at hd
        change ¬ Function.Surjective (fderiv ℝ (fun x' : X => F (p, x')) (z0.2 + x))
        rw [← hd]
        exact hn
    · rintro ⟨hp, x, hx, hFx, hn⟩
      refine ⟨hp, x - z0.2, ?_, ?_, ?_⟩
      · simpa [Cap, htr, htp] using hx
      · rw [hval]
        exact hFx
      · rw [hder]
        exact hn
  · intro p hp
    have hc : tp p ∈ closure Bad₀ := by
      change p ∈ tp ⁻¹' closure Bad₀
      rw [tp.preimage_closure]
      exact hp.1
    exact hcl₀ ⟨hc, hp.2⟩
  · intro p hp
    have hc := hd₀ hp
    have heq : V \ Bad = tp ⁻¹' (V₀ \ Bad₀) := rfl
    rw [heq, ← tp.preimage_closure]
    exact hc

/-- Using the same finite body shift `J = E.comp L` on the original full Banach space `BD`
(reusing AGY119's exact two-sided coordinate split `coord` and block inverse `block`), every
original zero `z0 ∈ O` admits an inner Sard box with exact bad projection, relative closure, and
dense regular complement. -/
theorem the_same_original_finite_shifts_give_the_actual_sard_inner_box :
  ∀ (BD : Type u) (X : Type v) (Y : Type w) (P : Type z)
  [NormedAddCommGroup BD] [NormedSpace ℝ BD] [CompleteSpace BD]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P],
  ∀ (F : BD × X → Y) (O : Set (BD × X)) (z0 : BD × X),
    IsOpen O → z0 ∈ O → ContDiffOn ℝ ∞ F O → F z0 = 0 →
  ∀ (c : ℕ),
    let C := EuclideanSpace ℝ (Fin c)
    ∀ (Q : X →L[ℝ] Y) (B : BD →L[ℝ] Y)
      (ell : Y →L[ℝ] C) (S : C →L[ℝ] Y) (R : Y →L[ℝ] X)
      (E : P →L[ℝ] BD) (L : C →L[ℝ] P),
    Q.IsFredholm →
    ell.comp Q = 0 → ell.comp S = ContinuousLinearMap.id ℝ C →
    Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell →
    (∀ y, R y ∈ Q.kerᗮ) →
    (ell.comp B).comp (E.comp L) = ContinuousLinearMap.id ℝ C →
    HasFDerivAt F (B.comp (ContinuousLinearMap.fst ℝ BD X) +
      Q.comp (ContinuousLinearMap.snd ℝ BD X)) z0 →
    ∃ (coord : BD ≃L[ℝ] ((ell.comp B).ker × C))
      (block : (Q.kerᗮ × C) ≃L[ℝ] Y)
      (U Cap : Set (BD × X)) (V Bad : Set BD),
      (∀ p : BD, ((coord p).1 : BD) = p - (E.comp L) ((ell.comp B) p) ∧
        (coord p).2 = (ell.comp B) p) ∧
      (∀ z : (ell.comp B).ker × C, coord.symm z = (z.1 : BD) + (E.comp L) z.2) ∧
      (∀ de : Q.kerᗮ × C, block de = Q (de.1 : X) + B ((E.comp L) de.2)) ∧
      (∀ y : Y, ((block.symm y).1 : X) = R (y - B ((E.comp L) (ell y))) ∧
        (block.symm y).2 = ell y) ∧
      IsOpen U ∧ z0 ∈ U ∧ U ⊆ Cap ∧ Cap ⊆ O ∧
      IsOpen V ∧ Prod.fst '' Cap ⊆ V ∧
      Bad = {p ∈ V | ∃ x : X, (p,x) ∈ Cap ∧ F (p,x) = 0 ∧
        ¬ Function.Surjective (fderiv ℝ (fun x' : X => F (p,x')) x)} ∧
      Bad ⊆ V ∧ closure Bad ∩ V ⊆ Bad ∧ V ⊆ closure (V \ Bad) := by
  intro BD X Y P _ _ _ _ _ _ _ _ _ _ _ F O z0 hO hz0 hF hFz0 c C Q B ell S R E L
    hQ heQ heS hQR hR hJ hDF
  obtain ⟨coord, block, hCoord, hCoordSymm, hBlock, hBlockSymm⟩ :=
    OriginalASDActualBodyFiniteShiftsGiveItsPhysicalZeroChart.the_same_finite_body_shift_has_its_actual_two_sided_block_inverse
      X Y BD P c Q B ell S R E L heQ heS hQR hR hJ
  obtain ⟨U, Cap, V, Bad, hU, hz0U, hUC, hCO, hV, hCV, hBad, hBV, hcl, hd⟩ :=
    translated_finite_shift_sard_inner_box BD X Y P F O z0 hO hz0 hF hFz0
      c Q B ell S R E L hQ heQ heS hQR hR hJ hDF coord hCoordSymm
  exact ⟨coord, block, U, Cap, V, Bad, hCoord, hCoordSymm, hBlock, hBlockSymm,
    hU, hz0U, hUC, hCO, hV, hCV, hBad, hBV, hcl, hd⟩

/-- Assemble the stagewise pointwise Sard inner boxes into a single countable family of closed
parameter cutoffs on `BD` whose union over `(n, i)` equals the exact locus of parameters with a
non-regular allowed zero in some stage `n`. -/
private theorem stagewise_countable_bad_projections
    (BD : Type u) (X : Type v) (Y : Type w) (P : Type z)
    [NormedAddCommGroup BD] [NormedSpace ℝ BD] [CompleteSpace BD]
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [SecondCountableTopology BD] [SecondCountableTopology X]
    (F : ℕ → BD × X → Y) (O : ℕ → Set (BD × X)) (OP : Set BD)
    (hOP : IsOpen OP)
    (hO : ∀ n, IsOpen (O n) ∧ ContDiffOn ℝ ∞ (F n) (O n))
    (hpoint : ∀ (n : ℕ) (z0 : BD × X), z0 ∈ O n → z0.1 ∈ OP → F n z0 = 0 →
      ∃ (c : ℕ) (Q : X →L[ℝ] Y) (B : BD →L[ℝ] Y)
        (ell : Y →L[ℝ] EuclideanSpace ℝ (Fin c))
        (S : EuclideanSpace ℝ (Fin c) →L[ℝ] Y) (R : Y →L[ℝ] X)
        (E : P →L[ℝ] BD) (L : EuclideanSpace ℝ (Fin c) →L[ℝ] P),
        Q.IsFredholm ∧ ell.comp Q = 0 ∧ ell.comp S = ContinuousLinearMap.id ℝ _ ∧
        Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell ∧
        (∀ y, R y ∈ Q.kerᗮ) ∧
        (ell.comp B).comp (E.comp L) = ContinuousLinearMap.id ℝ _ ∧
        HasFDerivAt (F n) (B.comp (ContinuousLinearMap.fst ℝ BD X) +
          Q.comp (ContinuousLinearMap.snd ℝ BD X)) z0) :
    ∃ (V I Bad : ℕ → Set BD),
      (∀ k, IsOpen (V k) ∧ IsClosed (I k) ∧ I k ⊆ V k ∧
        Bad k ⊆ V k ∧ closure (Bad k) ∩ V k ⊆ Bad k ∧
        V k ⊆ closure (V k \ Bad k)) ∧
      ∀ p ∈ OP, (p ∈ ⋃ k : ℕ, I k ∩ Bad k ↔
        ∃ (n : ℕ) (x : X), (p, x) ∈ O n ∧ F n (p, x) = 0 ∧
          ¬ Function.Surjective (fderiv ℝ (fun x' : X => F n (p, x')) x)) := by
  classical
  have hstage (n : ℕ) :
      ∃ (Vn In Badn : ℕ → Set BD),
        (∀ i, IsOpen (Vn i) ∧ IsClosed (In i) ∧ In i ⊆ Vn i ∧
          Badn i ⊆ Vn i ∧ closure (Badn i) ∩ Vn i ⊆ Badn i ∧
          Vn i ⊆ closure (Vn i \ Badn i)) ∧
        ∀ p ∈ OP, (p ∈ ⋃ i : ℕ, In i ∩ Badn i ↔
          ∃ x : X, (p, x) ∈ O n ∧ F n (p, x) = 0 ∧
            ¬ Function.Surjective (fderiv ℝ (fun x' : X => F n (p, x')) x)) := by
    apply OriginalASDRelativeGlobalRegularity.original_inner_charts_supply_the_actual_countable_closed_parameter_cutoffs
      BD X Y (F n) (O n) OP hOP
    intro z0 hz0 hp0 hFz0
    obtain ⟨c, Q, B, ell, S, R, E, L, hQ, heQ, heS, hQR, hR, hJ, hDF⟩ :=
      hpoint n z0 hz0 hp0 hFz0
    obtain ⟨_coord, _block, U, Cap, V, Bad, _hCoord, _hCoordSymm, _hBlock, _hBlockSymm,
        hU, hz0U, hUC, hCO, hV, hCV, hBad, hBV, hcl, hd⟩ :=
      the_same_original_finite_shifts_give_the_actual_sard_inner_box
        BD X Y P (F n) (O n) z0 (hO n).1 hz0 (hO n).2 hFz0
        c Q B ell S R E L hQ heQ heS hQR hR hJ hDF
    exact ⟨U, Cap, V, Bad, hU, hz0U, hUC, hCO, hV, hCV, hBad, hBV, hcl, hd⟩
  choose Vn In Badn hlocaln hexactn using hstage
  let V : ℕ → Set BD := fun k => Vn (Nat.unpair k).1 (Nat.unpair k).2
  let I : ℕ → Set BD := fun k => In (Nat.unpair k).1 (Nat.unpair k).2
  let Bad : ℕ → Set BD := fun k => Badn (Nat.unpair k).1 (Nat.unpair k).2
  refine ⟨V, I, Bad, fun k => hlocaln (Nat.unpair k).1 (Nat.unpair k).2, ?_⟩
  intro p hp
  constructor
  · intro hk
    obtain ⟨k, hpk⟩ := mem_iUnion.mp hk
    have hstageMem : p ∈ ⋃ i : ℕ, In (Nat.unpair k).1 i ∩ Badn (Nat.unpair k).1 i :=
      mem_iUnion.mpr ⟨(Nat.unpair k).2, hpk⟩
    obtain ⟨x, hxO, hFx, hns⟩ := (hexactn (Nat.unpair k).1 p hp).mp hstageMem
    exact ⟨(Nat.unpair k).1, x, hxO, hFx, hns⟩
  · rintro ⟨n, x, hxO, hFx, hns⟩
    obtain ⟨i, hpi⟩ := mem_iUnion.mp ((hexactn n p hp).mpr ⟨x, hxO, hFx, hns⟩)
    refine mem_iUnion.mpr ⟨Nat.pair n i, ?_⟩
    simpa [I, Bad, Nat.unpair_pair] using hpi

/-- Given the exact combined countable closed cutoffs on `BD`, apply AGY25's Baire residual
selection on the combined bad projections and extract a common regular sequence under any
prescribed positive budgets `budget j` and `1 / (j + 1)`. -/
private theorem common_regular_set_and_budgeted_sequence
    (BD : Type u) (X : Type v) (Y : Type w)
    [NormedAddCommGroup BD] [NormedSpace ℝ BD] [CompleteSpace BD]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (F : ℕ → BD × X → Y) (O : ℕ → Set (BD × X)) (OP : Set BD)
    (hOP : IsOpen OP) (h0OP : (0 : BD) ∈ OP)
    (V I Bad : ℕ → Set BD)
    (hlocal : ∀ k, IsOpen (V k) ∧ IsClosed (I k) ∧ I k ⊆ V k ∧
      Bad k ⊆ V k ∧ closure (Bad k) ∩ V k ⊆ Bad k ∧
      V k ⊆ closure (V k \ Bad k))
    (hexact : ∀ p ∈ OP, (p ∈ ⋃ k : ℕ, I k ∩ Bad k ↔
      ∃ (n : ℕ) (x : X), (p, x) ∈ O n ∧ F n (p, x) = 0 ∧
        ¬ Function.Surjective (fderiv ℝ (fun x' : X => F n (p, x')) x))) :
    let good := fun p : BD => ∀ (n : ℕ) (x : X), (p, x) ∈ O n → F n (p, x) = 0 →
      Function.Surjective (fderiv ℝ (fun x' : X => F n (p, x')) x)
    ∃ G : Set BD, G = {p ∈ OP | good p} ∧ IsGδ G ∧ OP ⊆ closure G ∧
      ∀ (budget : ℕ → ℝ), (∀ j, 0 < budget j) →
        ∃ p : ℕ → BD, Tendsto p atTop (𝓝 0) ∧
          ∀ j, p j ∈ G ∧ ‖p j‖ < min (budget j) (1 / (j + 1 : ℝ)) := by
  classical
  intro good
  obtain ⟨G, hG, hGδ, hdG, _hreg0, _hseq0⟩ :=
    OriginalASDRelativeSardBaire.original_countable_relative_cutoffs_select_a_regular_small_perturbation_sequence
      BD X Y (F 0) (O 0) OP hOP h0OP V I Bad hlocal (by
        intro p hp x hx hFx hns
        exact mem_iUnion.mp ((hexact p hp).mpr ⟨0, x, hx, hFx, hns⟩))
  have hGeq : G = {p ∈ OP | good p} := by
    ext p
    rw [hG]
    constructor
    · rintro ⟨hpOP, hpNotBad⟩
      refine ⟨hpOP, ?_⟩
      intro n x hxO hFx
      by_contra hns
      exact hpNotBad ((hexact p hpOP).mpr ⟨n, x, hxO, hFx, hns⟩)
    · rintro ⟨hpOP, hpGood⟩
      refine ⟨hpOP, ?_⟩
      intro hpBad
      obtain ⟨n, x, hxO, hFx, hns⟩ := (hexact p hpOP).mp hpBad
      exact hns (hpGood n x hxO hFx)
  refine ⟨G, hGeq, hGδ, hdG, ?_⟩
  intro budget hbudget
  have hex (j : ℕ) : ∃ p ∈ G, ‖p‖ < min (budget j) (1 / (j + 1 : ℝ)) := by
    have hr : 0 < min (budget j) (1 / (j + 1 : ℝ)) :=
      lt_min (hbudget j) (by positivity)
    obtain ⟨p, hpG, hdist⟩ := Metric.mem_closure_iff.mp (hdG h0OP) _ hr
    exact ⟨p, hpG, by simpa only [dist_zero_left] using hdist⟩
  choose p hpG hpNorm using hex
  refine ⟨p, ?_, fun j => ⟨hpG j, hpNorm j⟩⟩
  apply squeeze_zero_norm (fun j => (hpNorm j).le.trans (min_le_right _ _))
  simpa only [Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

/-- Across all stages `n : ℕ` simultaneously, the prescribed original finite body shifts
`E.comp L` on the full Banach space `BD` produce the exact common residual `Gδ` regular
parameter set `G = {p ∈ OP | good p}`, dense in `OP`, together with a common regular sequence
`p j → 0` obeying every positive stagewise budget `min (budget j) (1 / (j + 1))`. -/
theorem the_original_finite_body_shifts_give_the_same_common_regular_parameters :
  ∀ (BD : Type u) (X : Type v) (Y : Type w) (P : Type z)
  [NormedAddCommGroup BD] [NormedSpace ℝ BD] [CompleteSpace BD]
  [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [SecondCountableTopology BD] [SecondCountableTopology X],
  ∀ (F : ℕ → BD × X → Y) (O : ℕ → Set (BD × X)) (OP : Set BD),
    IsOpen OP → (0 : BD) ∈ OP →
    (∀ n, IsOpen (O n) ∧ ContDiffOn ℝ ∞ (F n) (O n)) →
    (∀ (n : ℕ) (z0 : BD × X), z0 ∈ O n → z0.1 ∈ OP → F n z0 = 0 →
      ∃ (c : ℕ) (Q : X →L[ℝ] Y) (B : BD →L[ℝ] Y)
        (ell : Y →L[ℝ] EuclideanSpace ℝ (Fin c))
        (S : EuclideanSpace ℝ (Fin c) →L[ℝ] Y) (R : Y →L[ℝ] X)
        (E : P →L[ℝ] BD) (L : EuclideanSpace ℝ (Fin c) →L[ℝ] P),
        Q.IsFredholm ∧ ell.comp Q = 0 ∧ ell.comp S = ContinuousLinearMap.id ℝ _ ∧
        Q.comp R = ContinuousLinearMap.id ℝ Y - S.comp ell ∧
        (∀ y, R y ∈ Q.kerᗮ) ∧
        (ell.comp B).comp (E.comp L) = ContinuousLinearMap.id ℝ _ ∧
        HasFDerivAt (F n) (B.comp (ContinuousLinearMap.fst ℝ BD X) +
          Q.comp (ContinuousLinearMap.snd ℝ BD X)) z0) →
    let good := fun p : BD => ∀ (n : ℕ) (x : X), (p,x) ∈ O n → F n (p,x) = 0 →
      Function.Surjective (fderiv ℝ (fun x' : X => F n (p,x')) x)
    ∃ G : Set BD, G = {p ∈ OP | good p} ∧ IsGδ G ∧ OP ⊆ closure G ∧
      ∀ (budget : ℕ → ℝ), (∀ j, 0 < budget j) →
        ∃ p : ℕ → BD, Tendsto p atTop (𝓝 0) ∧
          ∀ j, p j ∈ G ∧ ‖p j‖ < min (budget j) (1 / (j + 1 : ℝ)) := by
  intro BD X Y P _ _ _ _ _ _ _ _ _ _ _ _ _ F O OP hOP h0OP hO hpoint
  obtain ⟨V, I, Bad, hlocal, hexact⟩ :=
    stagewise_countable_bad_projections BD X Y P F O OP hOP hO hpoint
  exact common_regular_set_and_budgeted_sequence BD X Y F O OP hOP h0OP V I Bad hlocal hexact

end KnotHolonomy.ProofExecution20261113.OriginalASDActualBodyFiniteShiftsGiveCommonRegularParameters
