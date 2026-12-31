import KnotHolonomy.ProofExecution20261113.S4RoundL2Projection
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

noncomputable section
open MeasureTheory Set Filter Function KnotHolonomy.ProofExecution20261113.S4StereographicMetric
open scoped Topology NNReal ENNReal
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace KnotHolonomy.ProofExecution20261113.S4SameChiralCoordinateRangeAndNativeReturn

universe u v

private def recordBoundary (stage : String) : IO Unit := do
  let message := s!"B678:{stage}:NOT_PASS {← IO.monoMsNow}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_afeaf7fe4d7c_B678_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

/-- Conjugate the two field operators by the given coordinate isometry. -/
private theorem paired_field_properties
    {C F : Type*} [NormedAddCommGroup C] [NormedSpace ℂ C]
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP) (cM : Continuous PM)
    (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (bM : ∀ p z, ‖PM p z‖ ≤ ‖z‖)
    (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (P : S4 → F →L[ℂ] F)
    (hBlock : ∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) =
      Xi (WithLp.toLp 2 (PP p y, PM p z)))
    (hIdem : ∀ p (y : F), P p (P p y) = P p y) :
    Continuous P ∧ (∀ p y, ‖P p y‖ ≤ ‖y‖) ∧
      (∀ p y, PP p (PP p y) = PP p y) ∧ (∀ p z, PM p (PM p z) = PM p z) := by
  let coords : F ≃L[ℂ] C × C :=
    Xi.symm.toContinuousLinearEquiv.trans (WithLp.prodContinuousLinearEquiv 2 ℂ C C)
  have coords_apply (y z : C) : coords (Xi (WithLp.toLp 2 (y,z))) = (y,z) := by
    change WithLp.ofLp (Xi.symm (Xi (WithLp.toLp 2 (y,z)))) = (y,z)
    rw [Xi.symm_apply_apply]
  have coords_symm_apply (yz : C × C) : coords.symm yz = Xi (WithLp.toLp 2 yz) := rfl
  have conjugation : P = fun p =>
      coords.symm.toContinuousLinearMap.comp
        (((PP p).prodMap (PM p)).comp coords.toContinuousLinearMap) := by
    funext p
    ext y
    obtain ⟨⟨y, z⟩, rfl⟩ := coords.symm.surjective y
    rw [coords_symm_apply, hBlock]
    change Xi (WithLp.toLp 2 (PP p y, PM p z)) =
      coords.symm ((PP p).prodMap (PM p) (coords (Xi (WithLp.toLp 2 (y,z)))))
    rw [coords_apply, coords_symm_apply]
    rfl
  have hNorm : ∀ p y, ‖P p y‖ ≤ ‖y‖ := by
    intro p y
    obtain ⟨⟨y, z⟩, rfl⟩ := coords.symm.surjective y
    rw [coords_symm_apply, hBlock, Xi.norm_map, Xi.norm_map,
      WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
    exact Real.sqrt_le_sqrt (add_le_add
      (pow_le_pow_left₀ (norm_nonneg _) (bP p y) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (bM p z) 2))
  have half_idem (p : S4) (y z : C) :
      (PP p (PP p y), PM p (PM p z)) = (PP p y, PM p z) := by
    have h := hIdem p (Xi (WithLp.toLp 2 (y,z)))
    rw [hBlock, hBlock] at h
    exact congrArg WithLp.ofLp (Xi.injective h)
  exact ⟨conjugation ▸ (continuous_const.clm_comp
    ((cP.prod_mapL ℂ cM).clm_comp continuous_const)), hNorm,
    fun p y => congrArg Prod.fst (half_idem p y 0),
    fun p z => congrArg Prod.snd (half_idem p 0 z)⟩

run_cmd recordBoundary "PAIRED_FIELD_PROPERTIES_END"

/-- The isometry onto the actual range transports the original ambient operator. -/
private theorem native_return_of_range
    {H B : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup B] [NormedSpace ℂ B]
    (J : H →ₗᵢ[ℂ] B) (Q : B →L[ℂ] B)
    (hRange : Set.range J = Set.range Q) (hQNorm : ‖Q‖ ≤ 1)
    (hQIdem : ∀ f : B, Q (Q f) = Q f) :
    ∃ S : B →L[ℂ] H,
      ‖S‖ ≤ 1 ∧
      (∀ f : B, J (S f) = Q f) ∧ (∀ x : H, S (J x) = x) ∧
      ∀ A : B →L[ℂ] B, Q.comp A = A →
        let A₀ := S.comp (A.comp J.toContinuousLinearMap);
        (∀ x : H, J (A₀ x) = A (J x)) ∧ ‖A₀‖ ≤ ‖A‖ := by
  let R := LinearMap.range Q.toLinearMap
  have hJRange (x : H) : J x ∈ R := by
    change J x ∈ Set.range Q
    rw [← hRange]
    exact ⟨x, rfl⟩
  let JR : H →ₗᵢ[ℂ] R :=
    { J.toLinearMap.codRestrict R hJRange with
      norm_map' := J.norm_map }
  have hSurj : Function.Surjective JR := by
    intro f
    have hf : (f : B) ∈ Set.range J := by
      rw [hRange]
      exact f.property
    obtain ⟨x, hx⟩ := hf
    exact ⟨x, Subtype.ext hx⟩
  let I := LinearIsometryEquiv.ofSurjective JR hSurj
  have hI (x : H) : (I x : B) = J x := rfl
  let QR : B →L[ℂ] R := Q.rangeRestrict
  let S : B →L[ℂ] H := I.symm.toLinearIsometry.toContinuousLinearMap.comp QR
  have hJS (f : B) : J (S f) = Q f := by
    rw [← hI]
    change (I (I.symm (QR f)) : B) = Q f
    rw [I.apply_symm_apply]
    rfl
  have hS (f : B) : ‖S f‖ ≤ 1 * ‖f‖ := by
    rw [← J.norm_map, hJS]
    exact (Q.le_opNorm f).trans (mul_le_mul_of_nonneg_right hQNorm (norm_nonneg f))
  refine ⟨S, S.opNorm_le_bound zero_le_one hS, hJS, ?_, ?_⟩
  · intro x
    apply J.injective
    rw [hJS]
    obtain ⟨f, hf⟩ := hJRange x
    rw [← hf]
    exact hQIdem f
  · intro A hA A₀
    have hValue (x : H) : J (A₀ x) = A (J x) := by
      change J (S (A (J x))) = A (J x)
      rw [hJS]
      exact DFunLike.congr_fun hA (J x)
    refine ⟨hValue, A₀.opNorm_le_bound (norm_nonneg A) fun x => ?_⟩
    rw [← J.norm_map (A₀ x), hValue, ← J.norm_map x]
    exact A.le_opNorm (J x)

run_cmd recordBoundary "NATIVE_RETURN_CONSTRUCTION_END"

/-- The given same-chiral readout has exactly the range of the round projection. -/
theorem same_chiral_pair_readout_has_the_exact_round_ambient_projection_range_and_left_inverse :
    letI : MeasurableSpace S4 := S4RoundVolume.borelMeasurableSpace;
    let μ := S4RoundVolume.roundVolume;
    ∀ (SP : Type u) (SM : Type v) [NormedAddCommGroup SP] [NormedSpace ℂ SP]
      [NormedAddCommGroup SM] [NormedSpace ℂ SM],
    let H := WithLp 2 (SP × SM);
    ∀ n : ℕ,
    let C := EuclideanSpace ℂ (Fin n);
    let F := EuclideanSpace ℂ (Fin (n+n));
    let L := Lp F 2 μ;
    ∀ (PP PM : S4 → C →L[ℂ] C) (cP : Continuous PP)
      (bP : ∀ p y, ‖PP p y‖ ≤ ‖y‖) (cM : Continuous PM)
      (bM : ∀ p y, ‖PM p y‖ ≤ ‖y‖),
    let QP := S4RoundL2Projection.roundL2FieldOperator n PP cP bP;
    let QM := S4RoundL2Projection.roundL2FieldOperator n PM cM bM;
    ∀ (eP : SP ≃ LinearMap.range QP.toLinearMap) (eM : SM ≃ LinearMap.range QM.toLinearMap)
      (LP : SP →ₗᵢ[ℂ] Lp C 2 μ) (LM : SM →ₗᵢ[ℂ] Lp C 2 μ)
      (Xi : WithLp 2 (C × C) ≃ₗᵢ[ℂ] F) (J : H →ₗᵢ[ℂ] L)
      (P : S4 → F →L[ℂ] F),
      (∀ p (y z : C), P p (Xi (WithLp.toLp 2 (y,z))) = Xi (WithLp.toLp 2 (PP p y,PM p z))) →
      (∀ p (y : F), P p (P p y) = P p y) →
      (∀ x, LP x = (eP x : Lp C 2 μ)) →
      (∀ x, LM x = (eM x : Lp C 2 μ)) →
      (∀ x : H, (fun p : S4 => J x p) =ᵐ[μ]
        fun p : S4 => Xi (WithLp.toLp 2 (LP (WithLp.ofLp x).1 p,LM (WithLp.ofLp x).2 p))) →
    ∃ (c : Continuous P) (h : ∀ p y, ‖P p y‖ ≤ ‖y‖),
      let Q := S4RoundL2Projection.roundL2FieldOperator (n+n) P c h;
      Set.range J = Set.range Q ∧
      (∀ f : L, f ∈ Set.range J ↔ ((fun p : S4 => P p (f p)) =ᵐ[μ] f)) ∧
      ∃ S : L →L[ℂ] H,
        ‖S‖ ≤ 1 ∧
        (∀ f : L, J (S f) = Q f) ∧ (∀ x : H, S (J x) = x) ∧
        ∀ A : L →L[ℂ] L, Q.comp A = A →
          let A₀ := S.comp (A.comp J.toContinuousLinearMap);
          (∀ x : H, J (A₀ x) = A (J x)) ∧ ‖A₀‖ ≤ ‖A‖ := by
  intro μ SP SM _ _ _ _ H n C F L PP PM cP bP cM bM QP QM
    eP eM LP LM Xi J P hBlock hIdem hLP hLM hJ
  obtain ⟨c, h, hIdemP, hIdemM⟩ := paired_field_properties PP PM cP cM bP bM Xi P hBlock hIdem
  refine ⟨c, h, ?_⟩
  let Q := S4RoundL2Projection.roundL2FieldOperator (n+n) P c h
  change Set.range J = Set.range Q ∧ _
  obtain ⟨hQNorm, hQIdem, _, hRangeQ⟩ :=
    S4RoundL2Projection.roundL2FieldOperator_projection (n+n) P c h hIdem
  obtain ⟨_, _, _, hRangeP⟩ :=
    S4RoundL2Projection.roundL2FieldOperator_projection n PP cP bP hIdemP
  obtain ⟨_, _, _, hRangeM⟩ :=
    S4RoundL2Projection.roundL2FieldOperator_projection n PM cM bM hIdemM
  have hRange : Set.range J = Set.range Q := by
    apply Set.Subset.antisymm
    · rintro _ ⟨x, rfl⟩
      have hInP : LP (WithLp.ofLp x).1 ∈ Set.range QP := by
        rw [hLP]
        exact (eP (WithLp.ofLp x).1).property
      have hInM : LM (WithLp.ofLp x).2 ∈ Set.range QM := by
        rw [hLM]
        exact (eM (WithLp.ofLp x).2).property
      apply (hRangeQ (J x)).2
      filter_upwards [hJ x, (hRangeP _).1 hInP, (hRangeM _).1 hInM] with p hx hp hm
      change P p (J x p) = J x p
      rw [hx, hBlock, hp, hm]
    · intro f hf
      have hFix := (hRangeQ f).1 hf
      let first : F →L[ℂ] C :=
        (WithLp.fstL 2 ℂ C C).comp Xi.symm.toLinearIsometry.toContinuousLinearMap
      let second : F →L[ℂ] C :=
        (WithLp.sndL 2 ℂ C C).comp Xi.symm.toLinearIsometry.toContinuousLinearMap
      have hPack (z : F) : Xi (WithLp.toLp 2 (first z, second z)) = z :=
        Xi.apply_symm_apply z
      have hFirst (y z : C) : first (Xi (WithLp.toLp 2 (y,z))) = y := by
        change (WithLp.ofLp (Xi.symm (Xi (WithLp.toLp 2 (y,z))))).1 = y
        rw [Xi.symm_apply_apply]
      have hSecond (y z : C) : second (Xi (WithLp.toLp 2 (y,z))) = z := by
        change (WithLp.ofLp (Xi.symm (Xi (WithLp.toLp 2 (y,z))))).2 = z
        rw [Xi.symm_apply_apply]
      have hBlockAt (p : S4) (z : F) :
          P p z = Xi (WithLp.toLp 2 (PP p (first z), PM p (second z))) := calc
        P p z = P p (Xi (WithLp.toLp 2 (first z, second z))) := congrArg (P p) (hPack z).symm
        _ = _ := hBlock p (first z) (second z)
      let fP : Lp C 2 μ := first.compLp f
      let fM : Lp C 2 μ := second.compLp f
      have hValueP := first.coeFn_compLp (p := 2) f
      have hValueM := second.coeFn_compLp (p := 2) f
      have hInP : fP ∈ LinearMap.range QP.toLinearMap := by
        apply (hRangeP fP).2
        filter_upwards [hFix, hValueP] with p hPoint hCoord
        change PP p (fP p) = fP p
        change fP p = first (f p) at hCoord
        rw [hCoord, ← hFirst (PP p (first (f p))) (PM p (second (f p))), ← hBlockAt, hPoint]
      have hInM : fM ∈ LinearMap.range QM.toLinearMap := by
        apply (hRangeM fM).2
        filter_upwards [hFix, hValueM] with p hPoint hCoord
        change PM p (fM p) = fM p
        change fM p = second (f p) at hCoord
        rw [hCoord, ← hSecond (PP p (first (f p))) (PM p (second (f p))), ← hBlockAt, hPoint]
      let x : H := WithLp.toLp 2 (eP.symm ⟨fP,hInP⟩, eM.symm ⟨fM,hInM⟩)
      have hReadP : LP (WithLp.ofLp x).1 = fP := by
        change LP (eP.symm ⟨fP,hInP⟩) = fP
        rw [hLP, eP.apply_symm_apply]
      have hReadM : LM (WithLp.ofLp x).2 = fM := by
        change LM (eM.symm ⟨fM,hInM⟩) = fM
        rw [hLM, eM.apply_symm_apply]
      refine ⟨x, Lp.ext ?_⟩
      filter_upwards [hJ x, hValueP, hValueM] with p hx hp hm
      change fP p = first (f p) at hp
      change fM p = second (f p) at hm
      rw [hx, hReadP, hReadM, hp, hm, hPack]
  refine ⟨hRange, ?_, native_return_of_range J Q hRange hQNorm hQIdem⟩
  intro f
  rw [hRange]
  exact hRangeQ f

run_cmd recordBoundary "ACTUAL_ROUND_RANGE_AND_SAME_ACTION_END"
run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4SameChiralCoordinateRangeAndNativeReturn
