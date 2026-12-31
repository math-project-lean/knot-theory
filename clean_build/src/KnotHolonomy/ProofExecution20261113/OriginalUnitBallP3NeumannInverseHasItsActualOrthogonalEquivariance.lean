import KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3CompatibleDataHasItsActualOrthogonalPullback
import KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3WeakJetsHaveTheirActualOrthogonalPullback

noncomputable section
open Filter Set MeasureTheory Function
open scoped _root_.Topology MeasureTheory ContDiff BigOperators ENNReal NNReal InnerProductSpace Matrix
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

namespace KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannInverseHasItsActualOrthogonalEquivariance
universe u

open private E S μ σ C F M A G I basis coord coordL pack readH bulkDatum boundaryDatum from KnotHolonomy.ProofExecution20261113.OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces
open private smooth compatible graphPull graph_val action_zero test inverse_pull dataPull pullData_val data_first data_second pullLp_read read_pull bulk bulk_preserving boundary boundary_preserving pullF pullM from KnotHolonomy.ProofExecution20261113.OriginalUnitBallNeumannInverseCommutesWithItsActualOrthogonalDomainAction

private abbrev mixCoeff (Q : C ≃ₗᵢ[ℝ] C) (j k : I) : ℝ :=
  coord j (Q (basis k))

private theorem coord_pack (a : I → ℝ) (j : I) : coord j (pack a) = a j := by
  let v : EuclideanSpace ℝ I := WithLp.toLp 2 a
  change coord j (∑ i, v i • basis i) = _
  rw [basis.sum_repr_symm]
  exact congrArg (fun w : EuclideanSpace ℝ I => w j) (basis.repr.apply_symm_apply v)

private theorem coord_orthogonal (Q : C ≃ₗᵢ[ℝ] C) (j : I) (z : C) :
    coord j (Q z) = ∑ k, mixCoeff Q j k * coord k z := by
  calc
    _ = coordL j (Q (∑ k, coord k z • basis k)) := by rw [basis.sum_repr]; rfl
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul]
      apply Finset.sum_congr rfl
      intro k _
      change coord k z * mixCoeff Q j k = _
      exact mul_comm _ _

private theorem lp_mix_read {X : Type*} [MeasurableSpace X] {ν : Measure X}
    (r : I → ℝ) (u : I → Lp ℝ 2 ν) (f : I → X → ℝ)
    (h : ∀ k, (u k : X → ℝ) =ᵐ[ν] f k) :
    ((∑ k, r k • u k : Lp ℝ 2 ν) : X → ℝ) =ᵐ[ν] fun x => ∑ k, r k * f k x := by
  have hsum := Lp.coeFn_finsetSum Finset.univ (fun k => r k • u k)
  have hterm (k : I) := (Lp.coeFn_smul (r k) (u k)).trans ((h k).mono fun x hx => by
    change r k * u k x = r k * f k x
    rw [hx])
  filter_upwards [hsum, ae_all_iff.2 hterm] with x hx hX
  simp only [Finset.sum_apply] at hx
  exact hx.trans (Finset.sum_congr rfl (fun k _ => hX k))

private abbrev dataBulk (P : Submodule ℝ G) : P →ₗ[ℝ] F :=
  (LinearMap.fst ℝ F M).comp ((WithLp.linearEquiv 2 ℝ (F × M)).toLinearMap.comp P.subtype)

private abbrev dataBoundary (P : Submodule ℝ G) : P →ₗ[ℝ] M :=
  (LinearMap.snd ℝ F M).comp ((WithLp.linearEquiv 2 ℝ (F × M)).toLinearMap.comp P.subtype)

/-- The scalar boundary component represents the negative of the vector Neumann datum. -/
private theorem datum_mix {P : Submodule ℝ G} (hP : (P : Set G) = compatible)
    (R : E ≃ₗᵢ[ℝ] E) (Q : C ≃ₗᵢ[ℝ] C) (dy dz : I → P)
    (f f' : E → C) (h h' : S → C)
    (hF : f' =ᵐ[μ] fun x => Q (f (R x)))
    (hH : h' =ᵐ[σ] fun θ => Q (h (boundary R θ)))
    (hf : bulkDatum dy f) (hh : boundaryDatum dy h)
    (hf' : bulkDatum dz f') (hh' : boundaryDatum dz h') :
    ∀ j, dz j = ∑ k, mixCoeff Q j k • dataPull R hP (dy k) := by
  intro j
  apply Subtype.ext
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · change dataBulk P (dz j) = dataBulk P (∑ k, mixCoeff Q j k • dataPull R hP (dy k))
    rw [map_sum]
    simp only [map_smul]
    apply Lp.ext
    have hValue : (fun x => coord j (f' x)) =ᵐ[μ]
        fun x => ∑ k, mixCoeff Q j k * coord k (f (R x)) := by
      apply hF.mono
      intro x hx
      change coord j (f' x) = _
      rw [hx, coord_orthogonal]
    refine (hf' j).trans (hValue.trans (EventuallyEq.symm ?_))
    apply lp_mix_read
    intro k
    change (((WithLp.ofLp (dataPull R hP (dy k)).val).1 : F) : E → ℝ) =ᵐ[μ]
      fun x => coord k (f (R x))
    rw [pullData_val, data_first]
    exact read_pull R (hf k)
  · change dataBoundary P (dz j) = dataBoundary P (∑ k, mixCoeff Q j k • dataPull R hP (dy k))
    rw [map_sum]
    simp only [map_smul]
    apply Lp.ext
    have hValue : (fun θ => -coord j (h' θ)) =ᵐ[σ]
        fun θ => ∑ k, mixCoeff Q j k * -coord k (h (boundary R θ)) := by
      apply hH.mono
      intro θ hθ
      change -coord j (h' θ) = _
      rw [hθ, coord_orthogonal, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl (fun k _ => (mul_neg _ _).symm)
    refine (hh' j).trans (hValue.trans (EventuallyEq.symm ?_))
    apply lp_mix_read
    intro k
    change (((WithLp.ofLp (dataPull R hP (dy k)).val).2 : M) : S → ℝ) =ᵐ[σ]
      fun θ => -coord k (h (boundary R θ))
    rw [pullData_val, data_second]
    exact (pullLp_read (boundary R) (boundary_preserving R) _).trans
      ((boundary_preserving R).quasiMeasurePreserving.ae_eq_comp (hh k))

private abbrev scalarInverseZero {P : Submodule ℝ G} {H : Submodule ℝ A}
    {avg : H →L[ℝ] ℝ} (inv : P →L[ℝ] LinearMap.ker avg.toLinearMap) : P →ₗ[ℝ] F :=
  (PiLp.projₗ (𝕜 := ℝ) 2 (fun _ : Fin 5 => F) 0).comp
    (H.subtype.comp ((LinearMap.ker avg.toLinearMap).subtype.comp inv.toLinearMap))

/-- Combine the same scalar Green solutions in the original orthonormal adjoint basis. -/
private theorem inverse_mix_read {P : Submodule ℝ G} (hP : (P : Set G) = compatible)
    {H : Submodule ℝ A} (hH : (H : Set A) = closure {a | smooth a})
    {avg : H →L[ℝ] ℝ} (inv : P →L[ℝ] LinearMap.ker avg.toLinearMap)
    (R : E ≃ₗᵢ[ℝ] E) (Q : C ≃ₗᵢ[ℝ] C) (dy dz : I → P)
    (hinv : ∀ q : P, (inv (dataPull R hP q)).val = graphPull R hH (inv q).val)
    (hd : ∀ j, dz j = ∑ k, mixCoeff Q j k • dataPull R hP (dy k)) :
    readH (fun j => (inv (dz j)).val) 0 =ᵐ[μ]
      fun x => Q (readH (fun j => (inv (dy j)).val) 0 (R x)) := by
  let L : P →ₗ[ℝ] F := scalarInverseZero inv
  have hslot (j : I) : L (dz j) = ∑ k, mixCoeff Q j k • pullF R (L (dy k)) := by
    rw [hd j, map_sum]
    simp only [map_smul]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    change ((inv (dataPull R hP (dy k))).val.val 0 : F) = _
    rw [hinv, graph_val, action_zero]
    rfl
  have hread (j : I) : (L (dz j) : E → ℝ) =ᵐ[μ]
      fun x => ∑ k, mixCoeff Q j k * L (dy k) (R x) := by
    rw [hslot j]
    exact lp_mix_read _ _ _ (fun k => read_pull R (Filter.EventuallyEq.rfl : (L (dy k) : E → ℝ) =ᵐ[μ] _))
  filter_upwards [ae_all_iff.2 hread] with x hx
  apply basis.repr.injective
  ext j
  change coord j (pack (fun k => L (dz k) x)) = coord j (Q (pack (fun k => L (dy k) (R x))))
  rw [coord_pack, coord_orthogonal]
  simp only [coord_pack]
  exact hx j

set_option linter.style.haveILetI false in
set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 28000000 in
theorem the_same_unit_ball_p3_neumann_inverse_commutes_with_its_actual_orthogonal_pullback :
  let E4 := S4StereographicMetric.E4;
  let B := Metric.ball (0 : E4) 1;
  let S := ↥(Metric.sphere (0 : E4) 1);
  let μ := (volume : Measure E4).restrict B;
  let σ : Measure S := (volume : Measure E4).toSphere;
  let F := Lp ℝ 2 μ;
  let M := Lp ℝ 2 σ;
  let A := PiLp 2 (fun _ : Fin 5 => F);
  let G := WithLp 2 (F × M);
  let V := (μ Set.univ).toReal;
  let b := S4StereographicMetric.basis;
  let d := fun (f : E4 → ℝ) (i : Fin 4) (x : E4) => fderiv ℝ f x (b i);
  let Smooth : Set A := {a | ∃ f : E4 → ℝ, ContDiff ℝ ∞ f ∧
    ((a 0 : F) : E4 → ℝ) =ᵐ[μ] f ∧
    ∀ i : Fin 4, ((a i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i};
  let Weak : Set A := {a | ∀ φ : E4 → ℝ,
    ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ B →
    ∀ i : Fin 4, (∫ x : E4, (a i.succ : F) x * φ x ∂μ) =
      -(∫ x : E4, (a 0 : F) x * d φ i x ∂μ)};
  let C := Metric.closedBall (0 : E4) 1;
  let dc := fun (u : E4 → ℝ) (i : Fin 4) (x : E4) => fderivWithin ℝ u C x (b i);
  let lapC := fun (u : E4 → ℝ) (x : E4) =>
    ∑ i : Fin 4, fderivWithin ℝ (dc u i) C x (b i);
  let normalC := fun (u : E4 → ℝ) (θ : S) =>
    fderivWithin ℝ u C (θ : E4) (θ : E4);
  let normal := fun (u : E4 → ℝ) (θ : S) => fderiv ℝ u (θ : E4) (θ : E4);
  let lap := fun (u : E4 → ℝ) (x : E4) => ∑ i : Fin 4, fderiv ℝ (d u i) x (b i);
  0 < V ∧
  ∃ (H : Submodule ℝ A) (avg : H →L[ℝ] ℝ) (constant : ℝ →L[ℝ] H) (trace : H →L[ℝ] M),
    (H : Set A) = Weak ∧ (H : Set A) = closure Smooth ∧ IsClosed (H : Set A) ∧
    (∀ u v : H, (u.val 0 : F) = v.val 0 → u = v) ∧
    (∀ u : H, avg u = (∫ x : E4, (u.val 0 : F) x ∂μ) / V) ∧
    (∀ (t : ℝ), avg (constant t) = t ∧
      (((constant t).val 0 : F) : E4 → ℝ) =ᵐ[μ] (fun _ => t) ∧
      ((trace (constant t) : M) : S → ℝ) =ᵐ[σ] (fun _ => t) ∧
      (∀ i : Fin 4, (constant t).val i.succ = 0)) ∧
    (∀ u : H, ‖trace u‖ ^ 2 ≤ 32 * ‖u‖ ^ 2) ∧
    (∀ u : H, avg u = 0 → ‖u‖ ^ 2 ≤ 65 * ∑ i : Fin 4, ‖u.val i.succ‖ ^ 2) ∧
    (∀ (v : H) (f : E4 → ℝ), ContDiff ℝ ∞ f →
      ((v.val 0 : F) : E4 → ℝ) =ᵐ[μ] f →
      (∀ i : Fin 4, ((v.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d f i) →
      ((trace v : M) : S → ℝ) =ᵐ[σ] (fun θ : S => f (θ : E4))) ∧
    let test := fun (d : G) (u v : H) =>
      (∑ i : Fin 4, ∫ x : E4, (u.val i.succ : F) x * (v.val i.succ : F) x ∂μ) =
        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ * (trace v : M) θ ∂σ) -
          (∫ x : E4, ((WithLp.ofLp d).1 : F) x * (v.val 0 : F) x ∂μ);
    ∃ P : Submodule ℝ G,
      (P : Set G) = {d | (∫ x : E4, ((WithLp.ofLp d).1 : F) x ∂μ) =
                        (∫ θ : S, ((WithLp.ofLp d).2 : M) θ ∂σ)} ∧
      IsClosed (P : Set G) ∧
      ∃ inverse : P →L[ℝ] LinearMap.ker avg.toLinearMap,
        (∀ d : P,
          let u : H := (inverse d).val;
          avg u = 0 ∧
          ‖u‖ ≤ (65 * (1 + Real.sqrt 32)) * ‖d‖ ∧
          (∀ v : H, test d.val u v) ∧
          (∀ u' : H, avg u' = 0 → (∀ v : H, test d.val u' v) → u' = u)) ∧
        (∀ (u : E4 → ℝ) (a : H), ContDiff ℝ ∞ u → avg a = 0 →
          ((a.val 0 : F) : E4 → ℝ) =ᵐ[μ] u →
          (∀ i : Fin 4, ((a.val i.succ : F) : E4 → ℝ) =ᵐ[μ] d u i) →
          ∃ d₀ : P,
            (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] lap u ∧
            (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ] normal u ∧
            (inverse d₀).val = a) ∧
        let p : ℝ := 3;
          let ep : ℝ≥0∞ := 3;
          letI : Fact (1 ≤ ep) := ⟨by norm_num [ep]⟩;
          let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
          let surf := fun h : E4 → ℝ =>
            (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
            ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
              (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
          let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
          let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
            ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
          ∃ Aₚ > (0 : ℝ),
            (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
              ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
              surf hSmooth < ⊤ →
              (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
              (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
                (fun θ : S => hSmooth (θ : E4)) →
              let u : H := (inverse d₀).val;
              ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
                ContDiffOn ℝ ∞ uSmooth C ∧
                ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
                (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
                EqOn (lapC uSmooth) fSmooth C ∧
                (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
                ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
                (∫ x : E4, uSmooth x ∂μ) = 0 ∧
                (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
                TendstoUniformlyOn approximants uSmooth atTop C ∧
                (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
                TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
                MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
                (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
                W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
            let BN := fun h : S → ℝ =>
              (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            let Jp := Lp ℝ ep μ;
            (∀ (data : P) (h : S → ℝ),
              let f : E4 → ℝ := (WithLp.ofLp data.val).1;
              MemLp f ep μ → Measurable h → BN h < ⊤ →
              (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
              let u : H := (inverse data).val;
              ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
                (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
                (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
                (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
                  ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
                (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
                  (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
                    Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
            let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
            letI : MeasurableSpace C₀ := borel C₀;
            letI : BorelSpace C₀ := ⟨rfl⟩;
            let I := Fin (Module.finrank ℝ C₀);
            let basis := stdOrthonormalBasis ℝ C₀;
            let coord := fun (a : I) (z : C₀) => (basis.repr z) a;
            let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a;
            let VNorm := fun (f : E4 → C₀) => (eLpNorm f ep μ).toReal;
            let VB := fun h : S → C₀ =>
              (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
              ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
                (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
            ∃ lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap),
              (∀ (datum : I → P) (a : I), lift datum a = inverse (datum a)) ∧
              (∀ (f : E4 → C₀) (h : S → C₀),
                MemLp f 2 μ → MemLp f ep μ → Measurable h → MemLp h 2 σ → VB h < ⊤ →
                (∫ x : E4, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
                ∃ datum : I → P,
                  (∀ a : I, (((WithLp.ofLp (datum a).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                    (fun x => coord a (f x))) ∧
                  (∀ a : I, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ]
                    (fun θ => -(coord a (h θ)))) ∧
                  let u := fun a : I => (lift datum a).val;
                  let J := fun (v : I → H) (k : Fin 5) (x : E4) =>
                    sumCoord (fun a => ((v a).val k : F) x);
                  let T := fun (v : I → H) (θ : S) => sumCoord (fun a => (trace (v a) : M) θ);
                  let testV := fun (w v : I → H) =>
                    (∑ i : Fin 4, ∫ x : E4, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
                      -(∫ θ : S, inner ℝ (h θ) (T v θ) ∂σ) -
                      (∫ x : E4, inner ℝ (f x) (J v 0 x) ∂μ);
                  (∀ a, avg (u a) = 0) ∧ (∫ x : E4, J u 0 x ∂μ) = 0 ∧
                  (∀ v : I → H, testV u v) ∧
                  (∀ w : I → H, (∀ a, avg (w a) = 0) → (∀ v : I → H, testV w v) → w = u) ∧
                  ∃ (U₀ : E4 → C₀) (U₁ : Fin 4 → E4 → C₀) (U₂ : Fin 4 → Fin 4 → E4 → C₀),
                    U₀ =ᵐ[μ] J u 0 ∧
                    (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
                    MemLp U₀ ep μ ∧ (∀ i, MemLp (U₁ i) ep μ) ∧
                    (∀ i j, MemLp (U₂ i j) ep μ) ∧
                    (∀ i j, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                      tsupport ψ ⊆ B →
                      (∫ x : E4, ψ x • U₂ i j x ∂μ) = -(∫ x : E4, d ψ j x • U₁ i x ∂μ)) ∧
                    (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
                    VNorm U₀ + (∑ i : Fin 4, VNorm (U₁ i)) +
                      (∑ i : Fin 4, ∑ j : Fin 4, VNorm (U₂ i j)) ≤
                        (Module.finrank ℝ C₀ : ℝ) * Aₚ *
                          (VNorm f + (VB h).toReal ^ (1 / p))) ∧
              let B₀ := Lp C₀ ep σ;
              let B₁ := Lp C₀ ep (σ.prod σ);
              let gap := fun (h : S → C₀) (q : S × S) =>
                ((dS q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1);
              let U := Lp C₀ ep μ;
              let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
              let Weak := fun (f g : U) (i : Fin 4) =>
                ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
                  (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
              ∃ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
                (Trace : Set (B₀ × B₁)) =
                  {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
                (W : Set Jets) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
                  (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
                IsClosed (Trace : Set (B₀ × B₁)) ∧ IsClosed (W : Set Jets) ∧
                CompleteSpace Trace ∧ CompleteSpace W ∧ Function.Injective (fun a : W => a.val.1) ∧
                let Data := U × Trace;
                ∃ (defect : Data →L[ℝ] C₀) (avgV : W →L[ℝ] C₀) (lapV : W →L[ℝ] U),
                  (∀ y : Data, defect y =
                    (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) ∧
                  (∀ a : W, avgV a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
                  (∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) ∧
                  let Ya := LinearMap.ker defect.toLinearMap;
                  let Wa := LinearMap.ker avgV.toLinearMap;
                  IsClosed (Ya : Set Data) ∧ IsClosed (Wa : Set W) ∧
                  CompleteSpace Ya ∧ CompleteSpace Wa ∧
                  ∃ J : Ya →L[ℝ] Wa,
                    (∀ y : Ya, ‖(J y).val.val‖ ≤ 3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ * ‖y.val‖) ∧
                    (∀ y : Ya,
                      let f : E4 → C₀ := y.val.1;
                      let h : S → C₀ := y.val.2.val.1;
                      let a : W := (J y).val;
                      lapV a = y.val.1 ∧
                      ∃ datum : I → P,
                        (∀ j : I, (((WithLp.ofLp (datum j).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                          (fun x => coord j (f x))) ∧
                        (∀ j : I, (((WithLp.ofLp (datum j).val).2 : M) : S → ℝ) =ᵐ[σ]
                          (fun θ => -(coord j (h θ)))) ∧
                        let u := fun j : I => (lift datum j).val;
                        let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                          sumCoord (fun j => ((v j).val k : F) x);
                        let TH := fun (v : I → H) (θ : S) => sumCoord (fun j => (trace (v j) : M) θ);
                        ((fun x : E4 => a.val.1 x) =ᵐ[μ] JH u 0) ∧
                        (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] JH u i.succ) ∧
                        (∀ v : I → H,
                          (∑ i : Fin 4, ∫ x : E4, inner ℝ (a.val.2.1 i x) (JH v i.succ x) ∂μ) =
                            -(∫ θ : S, inner ℝ (h θ) (TH v θ) ∂σ) -
                            (∫ x : E4, inner ℝ (f x) (JH v 0 x) ∂μ))) ∧
                    ∀ (R : E4 ≃ₗᵢ[ℝ] E4) (Q : C₀ ≃ₗᵢ[ℝ] C₀),
                      let rS := fun θ : S => (⟨R (θ : E4), by
                        change dist (R (θ : E4)) 0 = 1
                        calc
                          dist (R (θ : E4)) 0 = ‖R (θ : E4)‖ := dist_zero_right _
                          _ = ‖(θ : E4)‖ := R.norm_map _
                          _ = dist (θ : E4) 0 := (dist_zero_right _).symm
                          _ = 1 := θ.property
                      ⟩ : S)
                      let r := fun k i : Fin 4 => inner ℝ (b k) (R (b i));
                      ∃ (pullBulk : U ≃ₗᵢ[ℝ] U) (pullTrace : Trace ≃ₗᵢ[ℝ] Trace)
                        (pullY : Ya ≃ₗᵢ[ℝ] Ya) (pullW : W ≃L[ℝ] W)
                        (pullZeroMean : Wa ≃L[ℝ] Wa),
                        (∀ f : U, (fun x : E4 => pullBulk f x) =ᵐ[μ] fun x => Q (f (R x))) ∧
                        (∀ h : Trace, (fun θ : S => (pullTrace h).val.1 θ) =ᵐ[σ]
                          fun θ => Q (h.val.1 (rS θ))) ∧
                        (∀ h : Trace, (fun q : S × S => (pullTrace h).val.2 q) =ᵐ[σ.prod σ]
                          fun q => Q (h.val.2 (rS q.1, rS q.2))) ∧
                        (∀ y : Ya, (pullY y).val = (pullBulk y.val.1, pullTrace y.val.2)) ∧
                        (∀ a : W,
                          (pullW a).val.1 = pullBulk a.val.1 ∧
                          (∀ i : Fin 4, (pullW a).val.2.1 i =
                            ∑ k : Fin 4, r k i • pullBulk (a.val.2.1 k)) ∧
                          (∀ i j : Fin 4, (pullW a).val.2.2 i j =
                            ∑ k : Fin 4, ∑ l : Fin 4, (r k i * r l j) • pullBulk (a.val.2.2 k l))) ∧
                        (∀ a : Wa, (pullZeroMean a).val = pullW a.val) ∧
                        ∀ y : Ya, pullZeroMean (J y) = J (pullY y)
:= by
  have hPullData := OriginalUnitBallP3CompatibleDataHasItsActualOrthogonalPullback.the_same_unit_ball_p3_compatible_data_has_its_actual_orthogonal_pullback.{0}
  have hPullJets := OriginalUnitBallP3WeakJetsHaveTheirActualOrthogonalPullback.the_same_unit_ball_p3_weak_jets_have_their_actual_orthogonal_pullback.{0}
  have original :=
    OriginalAdjointCoulombNeumannInverseOnItsActualCompleteSpaces.same_actual_adjoint_neumann_inverse_is_bounded_on_the_complete_coulomb_spaces
  dsimp only at original
  obtain ⟨hVol, H, avg, constant, trace, hScalarGraph⟩ := original
  obtain ⟨hHWeak, hHSmooth, hHClosed, hHFaithful, hAvg, hConst, hTrace, hCoercive, hTraceRead,
    hData⟩ := hScalarGraph
  obtain ⟨P, hCompatible, hPClosed, inverse, hWeakSolve, hSmoothSolve, hEstimate⟩ := hData
  intro E4 B S μ σ F M A G V b d Smooth Weak C dc lapC normalC normal lap
  refine ⟨hVol, H, avg, constant, trace, hHWeak, hHSmooth, hHClosed, hHFaithful, hAvg,
    hConst, hTrace, hCoercive, hTraceRead, P, hCompatible, hPClosed, inverse, hWeakSolve,
    hSmoothSolve, ?_⟩
  intro p ep dS surf N W₂
  let oldExponent : {e : ℝ≥0∞ // 1 ≤ e} := ⟨ENNReal.ofReal (3 : ℝ), by norm_num⟩
  let fixedExponent : {e : ℝ≥0∞ // 1 ≤ e} := ⟨3, by norm_num⟩
  have hExponent : oldExponent = fixedExponent := Subtype.ext (by norm_num [oldExponent, fixedExponent])
  let branchFor (exponent : {e : ℝ≥0∞ // 1 ≤ e}) : Prop :=
    let p : ℝ := 3;
    let ep : ℝ≥0∞ := exponent.val;
    letI : Fact (1 ≤ ep) := ⟨exponent.property⟩;
    let dS := fun (x y : S) => Real.arccos (inner ℝ (x : E4) (y : E4));
    let surf := fun h : E4 → ℝ =>
      (∫⁻ x : S, ENNReal.ofReal (|h (x : E4)| ^ p) ∂σ) +
      ∫⁻ q : S × S, ENNReal.ofReal (|h (q.2 : E4) - h (q.1 : E4)| ^ p /
        (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
    let N := fun f : E4 → ℝ => (eLpNorm f ep μ).toReal;
    let W₂ := fun f : E4 → ℝ => N f + (∑ i : Fin 4, N (dc f i)) +
      ∑ i : Fin 4, ∑ j : Fin 4, N (dc (dc f i) j);
    ∃ Aₚ > (0 : ℝ),
      (∀ (d₀ : P) (fSmooth hSmooth : E4 → ℝ),
        ContDiff ℝ ∞ fSmooth → ContDiff ℝ ∞ hSmooth →
        surf hSmooth < ⊤ →
        (((WithLp.ofLp d₀.val).1 : F) : E4 → ℝ) =ᵐ[μ] fSmooth →
        (((WithLp.ofLp d₀.val).2 : M) : S → ℝ) =ᵐ[σ]
          (fun θ : S => hSmooth (θ : E4)) →
        let u : H := (inverse d₀).val;
        ∃ (uSmooth : E4 → ℝ) (approximants : ℕ → E4 → ℝ),
          ContDiffOn ℝ ∞ uSmooth C ∧
          ((u.val 0 : F) : E4 → ℝ) =ᵐ[μ] uSmooth ∧
          (∀ i : Fin 4, ((u.val i.succ : F) : E4 → ℝ) =ᵐ[μ] dc uSmooth i) ∧
          EqOn (lapC uSmooth) fSmooth C ∧
          (∀ θ : S, normalC uSmooth θ = hSmooth (θ : E4)) ∧
          ((trace u : M) : S → ℝ) =ᵐ[σ] (fun θ : S => uSmooth (θ : E4)) ∧
          (∫ x : E4, uSmooth x ∂μ) = 0 ∧
          (∀ n, ContDiff ℝ ∞ (approximants n) ∧ HasCompactSupport (approximants n)) ∧
          TendstoUniformlyOn approximants uSmooth atTop C ∧
          (∀ i : Fin 4, TendstoUniformlyOn (fun n => d (approximants n) i) (dc uSmooth i) atTop C) ∧
          TendstoUniformlyOn (fun n => lap (approximants n)) (lapC uSmooth) atTop C ∧
          MemLp uSmooth ep μ ∧ (∀ i : Fin 4, MemLp (dc uSmooth i) ep μ) ∧
          (∀ i j : Fin 4, MemLp (dc (dc uSmooth i) j) ep μ) ∧
          W₂ uSmooth ≤ Aₚ * (N fSmooth + (surf hSmooth).toReal ^ (1 / p))) ∧
      let BN := fun h : S → ℝ =>
        (∫⁻ x : S, ENNReal.ofReal (|h x| ^ p) ∂σ) +
        ∫⁻ q : S × S, ENNReal.ofReal (|h q.2 - h q.1| ^ p /
          (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
      let Jp := Lp ℝ ep μ;
      (∀ (data : P) (h : S → ℝ),
        let f : E4 → ℝ := (WithLp.ofLp data.val).1;
        MemLp f ep μ → Measurable h → BN h < ⊤ →
        (((WithLp.ofLp data.val).2 : M) : S → ℝ) =ᵐ[σ] h →
        let u : H := (inverse data).val;
        ∃ (U₀ : Jp) (U₁ : Fin 4 → Jp) (U₂ : Fin 4 → Fin 4 → Jp),
          (fun x : E4 => U₀ x) =ᵐ[μ] ((u.val 0 : F) : E4 → ℝ) ∧
          (∀ i : Fin 4, (fun x : E4 => U₁ i x) =ᵐ[μ] ((u.val i.succ : F) : E4 → ℝ)) ∧
          (∀ i j : Fin 4, ∀ ψ : E4 → ℝ,
            ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
            (∫ x : E4, U₂ i j x * ψ x ∂μ) = -(∫ x : E4, U₁ i x * d ψ j x ∂μ)) ∧
          (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
          N (fun x : E4 => U₀ x) + (∑ i : Fin 4, N (fun x : E4 => U₁ i x)) +
            (∑ i : Fin 4, ∑ j : Fin 4, N (fun x : E4 => U₂ i j x)) ≤
              Aₚ * (N f + (BN h).toReal ^ (1 / p))) ∧
      let C₀ := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel;
      letI : MeasurableSpace C₀ := borel C₀;
      letI : BorelSpace C₀ := ⟨rfl⟩;
      let I := Fin (Module.finrank ℝ C₀);
      let basis := stdOrthonormalBasis ℝ C₀;
      let coord := fun (a : I) (z : C₀) => (basis.repr z) a;
      let sumCoord := fun (v : I → ℝ) => ∑ a : I, v a • basis a;
      let VNorm := fun (f : E4 → C₀) => (eLpNorm f ep μ).toReal;
      let VB := fun h : S → C₀ =>
        (∫⁻ x : S, ENNReal.ofReal (‖h x‖ ^ p) ∂σ) +
        ∫⁻ q : S × S, ENNReal.ofReal (‖h q.2 - h q.1‖ ^ p /
          (dS q.1 q.2) ^ (p + 2)) ∂(σ.prod σ);
      ∃ lift : (I → P) →L[ℝ] (I → LinearMap.ker avg.toLinearMap),
        (∀ (datum : I → P) (a : I), lift datum a = inverse (datum a)) ∧
        (∀ (f : E4 → C₀) (h : S → C₀),
          MemLp f 2 μ → MemLp f ep μ → Measurable h → MemLp h 2 σ → VB h < ⊤ →
          (∫ x : E4, f x ∂μ) + (∫ θ : S, h θ ∂σ) = 0 →
          ∃ datum : I → P,
            (∀ a : I, (((WithLp.ofLp (datum a).val).1 : F) : E4 → ℝ) =ᵐ[μ]
              (fun x => coord a (f x))) ∧
            (∀ a : I, (((WithLp.ofLp (datum a).val).2 : M) : S → ℝ) =ᵐ[σ]
              (fun θ => -(coord a (h θ)))) ∧
            let u := fun a : I => (lift datum a).val;
            let J := fun (v : I → H) (k : Fin 5) (x : E4) =>
              sumCoord (fun a => ((v a).val k : F) x);
            let T := fun (v : I → H) (θ : S) => sumCoord (fun a => (trace (v a) : M) θ);
            let testV := fun (w v : I → H) =>
              (∑ i : Fin 4, ∫ x : E4, inner ℝ (J w i.succ x) (J v i.succ x) ∂μ) =
                -(∫ θ : S, inner ℝ (h θ) (T v θ) ∂σ) -
                (∫ x : E4, inner ℝ (f x) (J v 0 x) ∂μ);
            (∀ a, avg (u a) = 0) ∧ (∫ x : E4, J u 0 x ∂μ) = 0 ∧
            (∀ v : I → H, testV u v) ∧
            (∀ w : I → H, (∀ a, avg (w a) = 0) → (∀ v : I → H, testV w v) → w = u) ∧
            ∃ (U₀ : E4 → C₀) (U₁ : Fin 4 → E4 → C₀) (U₂ : Fin 4 → Fin 4 → E4 → C₀),
              U₀ =ᵐ[μ] J u 0 ∧
              (∀ i : Fin 4, U₁ i =ᵐ[μ] J u i.succ) ∧
              MemLp U₀ ep μ ∧ (∀ i, MemLp (U₁ i) ep μ) ∧
              (∀ i j, MemLp (U₂ i j) ep μ) ∧
              (∀ i j, ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ →
                tsupport ψ ⊆ B →
                (∫ x : E4, ψ x • U₂ i j x ∂μ) = -(∫ x : E4, d ψ j x • U₁ i x ∂μ)) ∧
              (∀ᵐ x : E4 ∂μ, (∑ i : Fin 4, U₂ i i x) = f x) ∧
              VNorm U₀ + (∑ i : Fin 4, VNorm (U₁ i)) +
                (∑ i : Fin 4, ∑ j : Fin 4, VNorm (U₂ i j)) ≤
                  (Module.finrank ℝ C₀ : ℝ) * Aₚ *
                    (VNorm f + (VB h).toReal ^ (1 / p))) ∧
        let B₀ := Lp C₀ ep σ;
        let B₁ := Lp C₀ ep (σ.prod σ);
        let gap := fun (h : S → C₀) (q : S × S) =>
          ((dS q.1 q.2) ^ ((p + 2) / p))⁻¹ • (h q.2 - h q.1);
        let U := Lp C₀ ep μ;
        let Jets := U × ((Fin 4 → U) × (Fin 4 → Fin 4 → U));
        let Weak := fun (f g : U) (i : Fin 4) =>
          ∀ ψ : E4 → ℝ, ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ B →
            (∫ x : E4, ψ x • g x ∂μ) = -(∫ x : E4, d ψ i x • f x ∂μ);
        ∃ (Trace : Submodule ℝ (B₀ × B₁)) (W : Submodule ℝ Jets),
          (Trace : Set (B₀ × B₁)) =
            {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ] gap (fun θ : S => a.1 θ)} ∧
          (W : Set Jets) = {a | (∀ i : Fin 4, Weak a.1 (a.2.1 i) i) ∧
            (∀ i j : Fin 4, Weak (a.2.1 i) (a.2.2 i j) j)} ∧
          IsClosed (Trace : Set (B₀ × B₁)) ∧ IsClosed (W : Set Jets) ∧
          CompleteSpace Trace ∧ CompleteSpace W ∧ Function.Injective (fun a : W => a.val.1) ∧
          let Data := U × Trace;
          ∃ (defect : Data →L[ℝ] C₀) (avgV : W →L[ℝ] C₀) (lapV : W →L[ℝ] U),
            (∀ y : Data, defect y =
              (∫ x : E4, y.1 x ∂μ) + (∫ θ : S, y.2.val.1 θ ∂σ)) ∧
            (∀ a : W, avgV a = V⁻¹ • (∫ x : E4, a.val.1 x ∂μ)) ∧
            (∀ a : W, lapV a = ∑ i : Fin 4, a.val.2.2 i i) ∧
            let Ya := LinearMap.ker defect.toLinearMap;
            let Wa := LinearMap.ker avgV.toLinearMap;
            IsClosed (Ya : Set Data) ∧ IsClosed (Wa : Set W) ∧
            CompleteSpace Ya ∧ CompleteSpace Wa ∧
            ∃ J : Ya →L[ℝ] Wa,
              (∀ y : Ya, ‖(J y).val.val‖ ≤ 3 * (Module.finrank ℝ C₀ : ℝ) * Aₚ * ‖y.val‖) ∧
              (∀ y : Ya,
                let f : E4 → C₀ := y.val.1;
                let h : S → C₀ := y.val.2.val.1;
                let a : W := (J y).val;
                lapV a = y.val.1 ∧
                ∃ datum : I → P,
                  (∀ j : I, (((WithLp.ofLp (datum j).val).1 : F) : E4 → ℝ) =ᵐ[μ]
                    (fun x => coord j (f x))) ∧
                  (∀ j : I, (((WithLp.ofLp (datum j).val).2 : M) : S → ℝ) =ᵐ[σ]
                    (fun θ => -(coord j (h θ)))) ∧
                  let u := fun j : I => (lift datum j).val;
                  let JH := fun (v : I → H) (k : Fin 5) (x : E4) =>
                    sumCoord (fun j => ((v j).val k : F) x);
                  let TH := fun (v : I → H) (θ : S) => sumCoord (fun j => (trace (v j) : M) θ);
                  ((fun x : E4 => a.val.1 x) =ᵐ[μ] JH u 0) ∧
                  (∀ i : Fin 4, (fun x : E4 => a.val.2.1 i x) =ᵐ[μ] JH u i.succ) ∧
                  (∀ v : I → H,
                    (∑ i : Fin 4, ∫ x : E4, inner ℝ (a.val.2.1 i x) (JH v i.succ x) ∂μ) =
                      -(∫ θ : S, inner ℝ (h θ) (TH v θ) ∂σ) -
                      (∫ x : E4, inner ℝ (f x) (JH v 0 x) ∂μ)))
  have hOriginalThree : branchFor oldExponent := hEstimate (3 : ℝ) (by norm_num)
  have hEstimate₃ : branchFor fixedExponent := hExponent ▸ hOriginalThree
  obtain ⟨K, hK, hSmoothEstimate, hRough, hLiftSupply⟩ := hEstimate₃
  refine ⟨K, hK, hSmoothEstimate, hRough, ?_⟩
  intro C₀ indices coeffBasis coord₀ sumCoord VNorm VB
  obtain ⟨lift, hLift, hVector, hGraphs⟩ := hLiftSupply
  refine ⟨lift, hLift, hVector, ?_⟩
  intro B₀ B₁ gap U Jets weakJet
  obtain ⟨Trace, W, hTraceCarrier, hWeakCarrier, hTraceClosed, hWClosed, hTraceComplete,
    hWComplete, hWFaithful, defect, avgV, lapV, hDefect, hAvgV, hLapV, hYaClosed, hWaClosed,
    hYaComplete, hWaComplete, J, hBound, hJRead⟩ := hGraphs
  refine ⟨Trace, W, hTraceCarrier, hWeakCarrier, hTraceClosed, hWClosed, hTraceComplete,
    hWComplete, hWFaithful, defect, avgV, lapV, hDefect, hAvgV, hLapV, hYaClosed, hWaClosed,
    hYaComplete, hWaComplete, J, hBound, hJRead, ?_⟩
  intro R Q rS r
  have hTrace₃ := hTraceCarrier
  change (Trace : Set (B₀ × B₁)) = {a | (fun q : S × S => a.2 q) =ᵐ[σ.prod σ]
    fun q => ((Real.arccos (inner ℝ (q.1 : E) (q.2 : E))) ^ (((3 : ℝ) + 2) / 3))⁻¹ •
      (a.1 q.2 - a.1 q.1)} at hTrace₃
  rw [show (3 : ℝ) + 2 = 5 by norm_num] at hTrace₃
  let Coeff := KnotHolonomy.FullContracts20261013.ASDAdjoint.AdjointModel
  have hPullDataApp := @hPullData Coeff
    (inferInstanceAs (NormedAddCommGroup Coeff))
    (inferInstanceAs (InnerProductSpace ℝ Coeff))
    (inferInstanceAs (CompleteSpace Coeff))
    Trace defect hTrace₃ hDefect R Q
  obtain ⟨pullBulk, pullTrace, pullY, hDataRead⟩ := hPullDataApp
  have hBulkRead := hDataRead.1
  have hTraceRead₃ := hDataRead.2.1
  have hGapRead := hDataRead.2.2.1
  have hYRead := hDataRead.2.2.2.2
  have hPullJetsApp := @hPullJets Coeff
    (inferInstanceAs (NormedAddCommGroup Coeff))
    (inferInstanceAs (InnerProductSpace ℝ Coeff))
    (inferInstanceAs (CompleteSpace Coeff))
    W avgV lapV hWeakCarrier hAvgV hLapV R Q pullBulk hBulkRead
  obtain ⟨pullW, pullWa, hJetsRead⟩ := hPullJetsApp
  have hWRead := hJetsRead.1
  have hWaRead := hJetsRead.2.2.2
  refine ⟨pullBulk, pullTrace, pullY, pullW, pullWa,
    hBulkRead, hTraceRead₃, hGapRead, hYRead, hWRead, hWaRead, ?_⟩
  have hScalarSolve : ∀ q : P, avg (inverse q).val = 0 ∧
      (∀ v : H, test trace q.val (inverse q).val v) ∧
      ∀ w : H, avg w = 0 → (∀ v : H, test trace q.val w v) → w = (inverse q).val :=
    fun q => ⟨(hWeakSolve q).1, (hWeakSolve q).2.2.1, (hWeakSolve q).2.2.2⟩
  have hScalarPull (q : P) :
      (inverse (dataPull R hCompatible q)).val = graphPull R hHSmooth (inverse q).val :=
    inverse_pull R hHSmooth hHClosed trace hTraceRead avg hAvg hCompatible inverse hScalarSolve q
  intro y
  have hOldReadout := (hJRead y).2
  obtain ⟨dy, hOldReadout⟩ := hOldReadout
  have hfy := hOldReadout.1
  have hhy := hOldReadout.2.1
  have h0y := hOldReadout.2.2.1
  have hNewReadout := (hJRead (pullY y)).2
  obtain ⟨dz, hNewReadout⟩ := hNewReadout
  have hfz := hNewReadout.1
  have hhz := hNewReadout.2.1
  have h0z := hNewReadout.2.2.1
  have hDataBulk : (fun x : E => (pullY y).val.1 x) =ᵐ[μ]
      fun x => Q (y.val.1 (R x)) := by
    rw [hYRead]
    exact hBulkRead _
  have hDataBoundary : (fun θ : S => (pullY y).val.2.val.1 θ) =ᵐ[σ]
      fun θ => Q (y.val.2.val.1 (boundary R θ)) := by
    rw [hYRead]
    exact hTraceRead₃ _
  have hMixedDatum := datum_mix hCompatible R Q dy dz _ _ _ _ hDataBulk hDataBoundary hfy hhy hfz hhz
  have hMixedU := inverse_mix_read hCompatible hHSmooth inverse R Q dy dz hScalarPull hMixedDatum
  have hOld : (fun x : E => (J y).val.val.1 x) =ᵐ[μ]
      readH (fun j => (inverse (dy j)).val) 0 := by
    simpa only [hLift] using h0y
  have hNew : (fun x : E => (J (pullY y)).val.val.1 x) =ᵐ[μ]
      readH (fun j => (inverse (dz j)).val) 0 := by
    simpa only [hLift] using h0z
  have hRead : (fun x : E => Q ((J y).val.val.1 (R x))) =ᵐ[μ]
      (fun x : E => Q (readH (fun j => (inverse (dy j)).val) 0 (R x))) :=
    ((bulk_preserving R).quasiMeasurePreserving.ae_eq_comp hOld).mono
      (fun _ h => congrArg Q h)
  have hZero : pullBulk (J y).val.val.1 = (J (pullY y)).val.val.1 :=
    Lp.ext ((hBulkRead (J y).val.val.1).trans (EventuallyEq.trans hRead (hNew.trans hMixedU).symm))
  have hPulledZero : (pullWa (J y)).val.val.1 = (J (pullY y)).val.val.1 :=
    (congrArg (fun a : W => a.val.1) (hWaRead (J y))).trans
      (((hWRead (J y).val).1).trans hZero)
  exact Subtype.ext (hWFaithful hPulledZero)

#print axioms the_same_unit_ball_p3_neumann_inverse_commutes_with_its_actual_orthogonal_pullback

end KnotHolonomy.ProofExecution20261113.OriginalUnitBallP3NeumannInverseHasItsActualOrthogonalEquivariance
