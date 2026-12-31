import KnotHolonomy.ProofExecution20261113.OriginalASDActualWeightedAtlasAndFredholm
import KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicFiniteFourierCoresApproximateEveryActualOrderedJet

noncomputable section
open Set Function MeasureTheory Filter ContinuousLinearMap KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open scoped Topology ContDiff MeasureTheory ENNReal InnerProductSpace BigOperators Matrix.Norms.Elementwise Pointwise
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

namespace KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyCutoffHasItsActualRightCompactGraphDefect
universe u

private def expectedType : Prop :=
    let E := EuclideanSpace ℝ (Fin 4)
    let I := Fin 3 × Fin 4
    let C := EuclideanSpace ℝ I
    let M := C →L[ℝ] C
    let G4 := Matrix (Fin 4) (Fin 4) ℝ
    let d := fun (j : Fin 4) => EuclideanSpace.single j (1 : ℝ)
    let w := 2 * Real.pi
    let box := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioo (-Real.pi) Real.pi}
    let closedBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Icc (-Real.pi) Real.pi}
    let haarBox := {x : E | ∀ j : Fin 4, WithLp.ofLp x j ∈ Ioc (-Real.pi) Real.pi}
    let Hodge := FourCoordinatePhysicalHodgeCoefficients.physicalHodgeCoefficient
    let b := fun r : Fin 3 => (Fin.castLE (by decide : 3 ≤ 6) r : Fin 6)
    let raw := fun (g : G4) (r j i : Fin 4) =>
      Fin.cases (-(g⁻¹ j i)) (fun q : Fin 3 =>
        ∑ k : Fin 6, ((if k = b q then 1 else 0) + Hodge g (b q) k) *
          ((if j = ASDGeometry.pairFirst k ∧ i = ASDGeometry.pairSecond k then 1 else 0) -
           (if j = ASDGeometry.pairSecond k ∧ i = ASDGeometry.pairFirst k then 1 else 0))) r
    let a := fun (g : G4) (j : Fin 4) =>
      Matrix.toEuclideanCLM (n := I) (𝕜 := ℝ)
        (fun (r s : I) => if r.1 = s.1 then
          Fin.cases (-1 : ℝ) (fun _ : Fin 3 => 1) r.2 * raw g r.2 j s.2 else 0)
    let a0 := a (1 : G4)
    letI : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
    let T := UnitAddTorus (Fin 4)
    let ν : Measure T := volume
    let readBox := fun (z : T) =>
      (WithLp.toLp 2 (w • (UnitAddTorus.measurableEquivPiIoc
        (fun _ : Fin 4 => -(1 / 2 : ℝ)) z).1) : E)
    let toT := fun (x : E) (j : Fin 4) => ((WithLp.ofLp x j / w : ℝ) : UnitAddCircle)
    let H := Lp C 2 ν
    let W1 := PiLp 2 (fun _ : Option (Fin 4) => H)
    let W2 := PiLp 2 (fun _ : Option (Fin 4 × Option (Fin 4)) => H)
    let fc := fun (f : H) (r : I) (k : Fin 4 → ℤ) =>
      UnitAddTorus.mFourierCoeff (fun z : T => (WithLp.ofLp (f z) r : ℂ)) k
    let mult := fun (j : Fin 4) (k : Fin 4 → ℤ) => Complex.I * (k j : ℂ)
    let jet1 := fun (u : W1) => ∀ (r : I) (j : Fin 4) (k : Fin 4 → ℤ),
      fc (WithLp.ofLp u (some j)) r k = mult j k * fc (WithLp.ofLp u none) r k
    ∀ (U : Set E), IsOpen U → U ⊆ box →
    ∀ (θ : E → ℝ), ContDiff ℝ ∞ θ →
    ∀ (Aphys Aper : Fin 4 → E → M) (lower Bper : E → M),
      (∀ j, ContDiff ℝ ∞ (Aper j)) → ContDiff ℝ ∞ Bper →
      (∀ j, ∀ x ∈ interior {x | θ x = 1} ∩ U, Aper j x = Aphys j x) →
      (∀ x ∈ interior {x | θ x = 1} ∩ U, Bper x = lower x) →
    ∀ (S1 : Submodule ℝ W1), (S1 : Set W1) = {u | jet1 u} →
    ∀ (J P : S1 →L[ℝ] H),
      (∀ u : S1, J u = WithLp.ofLp (u : W1) none) →
      (∀ u : S1, (fun z => P u z) =ᵐ[ν] fun z =>
        (∑ j : Fin 4, Aper j (readBox z) (WithLp.ofLp (u : W1) (some j) z)) +
          Bper (readBox z) (J u z)) →
      (∀ R : ℕ, 0 < R → ∃ F10 : S1 →L[ℝ] H,
        FiniteDimensional ℝ F10.range ∧ ‖J - F10‖ ≤ (R : ℝ)⁻¹) →
      ∀ (χ : E → ℝ), ContDiff ℝ ∞ χ → HasCompactSupport χ →
        tsupport χ ⊆ interior {x | θ x = 1} ∩ U →
        let dχ := fun (j : Fin 4) (x : E) => fderiv ℝ χ x (d j);
        let Tχ := {z : T | readBox z ∈ tsupport χ};
        let sym := fun (z : T) (v : C) =>
          ∑ j : Fin 4, (dχ j (readBox z)) • Aphys j (readBox z) v;
        ∃ (MX : S1 →L[ℝ] S1) (MY Sχ : H →L[ℝ] H) (Dχ : S1 →L[ℝ] H),
          (∀ h : H, (fun z => MY h z) =ᵐ[ν] fun z => χ (readBox z) • h z) ∧
          (∀ h : H, (fun z => Sχ h z) =ᵐ[ν] fun z => sym z (h z)) ∧
          (∀ u : S1, J (MX u) = MY (J u) ∧
            ∀ j : Fin 4, (fun z => WithLp.ofLp (MX u : W1) (some j) z) =ᵐ[ν] fun z =>
              χ (readBox z) • WithLp.ofLp (u : W1) (some j) z + dχ j (readBox z) • J u z) ∧
          (∀ u : S1, ∀ j : Option (Fin 4), ∀ᵐ z ∂ν,
            z ∉ Tχ → WithLp.ofLp (MX u : W1) j z = 0) ∧
          (∀ u : S1, ∀ᵐ z ∂ν, z ∉ Tχ → Dχ u z = 0) ∧
          Dχ = P.comp MX - MY.comp P ∧ Dχ = Sχ.comp J ∧ IsCompactOperator (Dχ : S1 → H) ∧
          (∀ R : ℕ, 0 < R → ∃ DχR : S1 →L[ℝ] H,
            FiniteDimensional ℝ DχR.range ∧ ‖Dχ-DχR‖ ≤ ‖Sχ‖ * (R : ℝ)⁻¹) ∧
          ∀ (Y : Type u) [NormedAddCommGroup Y] [NormedSpace ℝ Y] (out : H →L[ℝ] Y),
            out.comp (P.comp MX) - out.comp (MY.comp P) = out.comp (Sχ.comp J) ∧
            IsCompactOperator ((out.comp Dχ : S1 →L[ℝ] Y) : S1 → Y)


open private E4 C12 FibreIndex Torus4 Haar4 H12 W1 graph1 graph1_mem fcRead_apply frequency
  openBox closedBox lattice physicalRead physicalRead_in_closed periodize periodize_contDiff
  periodize_periodic periodize_closedBox periodize_derivative End12 read0 graphDerivative
  coefficientMultiplier coefficientMultiplier_value graphMultiplier graphMultiplier_values
  compact_of_fourier_tails
  from KnotHolonomy.ProofExecution20261113.OriginalASDBodyChartParametrix

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

private abbrev cutoffDerivative (χ : E4 → ℝ) (j : Fin 4) (x : E4) : ℝ :=
  fderiv ℝ χ x (EuclideanSpace.single j (1 : ℝ))

private theorem cutoffDerivative_zero {χ : E4 → ℝ} {x : E4} (hx : x ∉ tsupport χ)
    (j : Fin 4) : cutoffDerivative χ j x = 0 := by
  unfold cutoffDerivative
  rw [fderiv_of_notMem_tsupport ℝ hx]
  rfl

private def scalarEnd : ℝ →L[ℝ] End12 :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ C12)

private theorem scalarEnd_apply (c : ℝ) (v : C12) : scalarEnd c v = c • v := rfl

private theorem buildCutoffMaps {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hcχ : HasCompactSupport χ) (hbox : tsupport χ ⊆ openBox) :
    ∃ (MX : graph1 →L[ℝ] graph1) (MY : H12 →L[ℝ] H12),
      (∀ h : H12, (fun z => MY h z) =ᵐ[Haar4] fun z => χ (physicalRead z) • h z) ∧
      (∀ u : graph1, read0 (MX u) = MY (read0 u)) ∧
      ∀ (u : graph1) (j : Fin 4),
        (fun z => graphDerivative j (MX u) z) =ᵐ[Haar4]
          fun z => χ (physicalRead z) • graphDerivative j u z +
            cutoffDerivative χ j (physicalRead z) • read0 u z := by
  let φ := periodize χ
  have hφ : ContDiff ℝ ∞ φ := periodize_contDiff hχ hcχ
  let a : E4 → End12 := scalarEnd ∘ φ
  have ha : ContDiff ℝ ∞ a := scalarEnd.contDiff.comp hφ
  have hpa (n : Fin 4 → ℤ) (x : E4) : a (x + lattice n) = a x :=
    congrArg scalarEnd (periodize_periodic χ n x)
  have hvalue (z : Torus4) : φ (physicalRead z) = χ (physicalRead z) :=
    periodize_closedBox ((subset_tsupport χ).trans hbox) (physicalRead_in_closed z)
  have hderiv (z : Torus4) (j : Fin 4) :
      cutoffDerivative φ j (physicalRead z) = cutoffDerivative χ j (physicalRead z) := by
    let d := EuclideanSpace.single j (1 : ℝ)
    change fderiv ℝ (periodize χ) (physicalRead z) d = cutoffDerivative χ j (physicalRead z)
    rw [periodize_derivative χ hχ hcχ]
    exact periodize_closedBox
      ((subset_tsupport _).trans ((tsupport_fderiv_apply_subset ℝ d).trans hbox))
      (physicalRead_in_closed z)
  have hda (x : E4) (j : Fin 4) :
      fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ)) = scalarEnd (cutoffDerivative φ j x) := by
    change fderiv ℝ (scalarEnd ∘ φ) x (EuclideanSpace.single j (1 : ℝ)) = _
    rw [(scalarEnd.hasFDerivAt.comp x (hφ.differentiable (by simp) x).hasFDerivAt).fderiv]
    rfl
  let MX := graphMultiplier a ha hpa
  have hχEnd : Continuous (scalarEnd ∘ χ) := scalarEnd.continuous.comp hχ.continuous
  let MY := coefficientMultiplier (scalarEnd ∘ χ) hχEnd
  have hMY (v : H12) :
      (fun z => MY v z) =ᵐ[Haar4] fun z => χ (physicalRead z) • v z :=
    coefficientMultiplier_value (scalarEnd ∘ χ) hχEnd v
  have hA (v : H12) :
      (fun z => coefficientMultiplier a ha.continuous v z) =ᵐ[Haar4]
        fun z => χ (physicalRead z) • v z := by
    filter_upwards [coefficientMultiplier_value a ha.continuous v] with z hz
    simpa only [a, Function.comp_apply, hvalue, scalarEnd_apply] using hz
  refine ⟨MX, MY, hMY, ?_, ?_⟩
  · intro u
    have hzero := (graphMultiplier_values a ha hpa u).1
    change read0 (MX u) = _ at hzero
    rw [hzero]
    apply Lp.ext
    exact (hA (read0 u)).trans (hMY (read0 u)).symm
  · intro u j
    let da : E4 → End12 := fun x => fderiv ℝ a x (EuclideanSpace.single j (1 : ℝ))
    have hcont : Continuous da := (ha.continuous_fderiv (by simp)).clm_apply continuous_const
    have hj : graphDerivative j (MX u) =
        coefficientMultiplier a ha.continuous (graphDerivative j u) +
          coefficientMultiplier da hcont (read0 u) :=
      (graphMultiplier_values a ha hpa u).2 j
    rw [hj]
    filter_upwards [
      Lp.coeFn_add (coefficientMultiplier a ha.continuous (graphDerivative j u))
        (coefficientMultiplier da hcont (read0 u)),
      hA (graphDerivative j u), coefficientMultiplier_value da hcont (read0 u)]
      with z hadd hfirst hsecond
    rw [hadd]
    change coefficientMultiplier a ha.continuous (graphDerivative j u) z +
      coefficientMultiplier da hcont (read0 u) z = _
    rw [hfirst, hsecond]
    simp only [da, hda, hderiv, scalarEnd_apply]

private theorem buildCutoffDefect {χ : E4 → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (Aphys Aper : Fin 4 → E4 → End12) (Bper : E4 → End12)
    (hAper : ∀ j, Continuous (Aper j))
    (hmatch : ∀ j x, x ∈ tsupport χ → Aper j x = Aphys j x)
    (P : graph1 →L[ℝ] H12)
    (hP : ∀ u : graph1, (fun z => P u z) =ᵐ[Haar4]
      fun z => (∑ j, Aper j (physicalRead z) (graphDerivative j u z)) +
        Bper (physicalRead z) (read0 u z))
    (MX : graph1 →L[ℝ] graph1) (MY : H12 →L[ℝ] H12)
    (hMY : ∀ h : H12, (fun z => MY h z) =ᵐ[Haar4] fun z => χ (physicalRead z) • h z)
    (hzero : ∀ u : graph1, read0 (MX u) = MY (read0 u))
    (hfirst : ∀ (u : graph1) (j : Fin 4), (fun z => graphDerivative j (MX u) z) =ᵐ[Haar4]
      fun z => χ (physicalRead z) • graphDerivative j u z +
        cutoffDerivative χ j (physicalRead z) • read0 u z) :
    ∃ S : H12 →L[ℝ] H12,
      (∀ h : H12, (fun z => S h z) =ᵐ[Haar4]
        fun z => ∑ j, cutoffDerivative χ j (physicalRead z) • Aphys j (physicalRead z) (h z)) ∧
      P.comp MX - MY.comp P = S.comp read0 := by
  let symbol (x : E4) : End12 := ∑ j, cutoffDerivative χ j x • Aper j x
  have hsymbol : Continuous symbol := by
    apply continuous_finsetSum
    intro j _
    exact ((hχ.continuous_fderiv (by simp)).clm_apply continuous_const).smul (hAper j)
  let S := coefficientMultiplier symbol hsymbol
  have hS (h : H12) :
      (fun z => S h z) =ᵐ[Haar4]
        fun z => ∑ j, cutoffDerivative χ j (physicalRead z) • Aper j (physicalRead z) (h z) := by
    filter_upwards [coefficientMultiplier_value symbol hsymbol h] with z hz
    simpa only [symbol, _root_.sum_apply, smul_apply] using hz
  refine ⟨S, ?_, ?_⟩
  · intro h
    filter_upwards [hS h] with z hz
    rw [hz]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hx : physicalRead z ∈ tsupport χ
    · rw [hmatch j _ hx]
    · simp only [cutoffDerivative_zero hx j, zero_smul]
  · apply ContinuousLinearMap.ext
    intro u
    apply Lp.ext
    change (fun z => (P (MX u) - MY (P u)) z) =ᵐ[Haar4] fun z => S (read0 u) z
    filter_upwards [Lp.coeFn_sub (P (MX u)) (MY (P u)), hP (MX u),
      hMY (P u), hP u, hMY (read0 u), ae_all_iff.mpr (hfirst u), hS (read0 u)]
      with z hsub hpMX hmy hp hmy0 hmx1 hs
    rw [hsub]
    change P (MX u) z - MY (P u) z = S (read0 u) z
    rw [hpMX, hmy, hp, hzero u, hmy0, hs]
    simp only [hmx1, map_add, map_smul, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
    abel

private theorem cutoffFiniteRank {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J : X →L[ℝ] H12) (S : H12 →L[ℝ] H12)
    (happrox : ∀ R : ℕ, 0 < R → ∃ F : X →L[ℝ] H12,
      FiniteDimensional ℝ F.range ∧ ‖J - F‖ ≤ (R : ℝ)⁻¹) :
    IsCompactOperator (S.comp J : X → H12) ∧
      ∀ R : ℕ, 0 < R → ∃ D : X →L[ℝ] H12,
        FiniteDimensional ℝ D.range ∧ ‖S.comp J - D‖ ≤ ‖S‖ * (R : ℝ)⁻¹ := by
  have hsucc (n : ℕ) := happrox (n + 1) (Nat.succ_pos n)
  choose F hF using hsucc
  have hc : IsCompactOperator (J : X → H12) :=
    compact_of_fourier_tails J F (fun n => (hF n).1) (fun n => by
      simpa only [Nat.cast_add, Nat.cast_one] using (hF n).2)
  refine ⟨hc.clm_comp S, ?_⟩
  intro R hR
  obtain ⟨G, hG, hnorm⟩ := happrox R hR
  refine ⟨S.comp G, ?_, ?_⟩
  · let _ : FiniteDimensional ℝ G.range := hG
    change FiniteDimensional ℝ (LinearMap.range (S.toLinearMap.comp G.toLinearMap))
    rw [LinearMap.range_comp]
    infer_instance
  · rw [← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hnorm (norm_nonneg S))

theorem the_actual_periodic_body_cutoff_has_its_literal_right_compact_defect : expectedType := by
  dsimp only [expectedType]
  intro U _ hU θ _ Aphys Aper _ Bper hAper _ hA _ S1 hS J P hJ hP hApprox χ hχ hcχ hs
  have hgraph : S1 = graph1 := by
    ext v
    have hv := Set.ext_iff.mp hS v
    change (v ∈ S1 ↔ ∀ (r : FibreIndex) (j : Fin 4) (k : Fin 4 → ℤ),
      UnitAddTorus.mFourierCoeff (fun z : Torus4 => (((v.ofLp (some j)) z).ofLp r : ℂ)) k =
        Complex.I * (k j : ℂ) *
          UnitAddTorus.mFourierCoeff (fun z : Torus4 => (((v.ofLp none) z).ofLp r : ℂ)) k) at hv
    rw [hv, graph1_mem]
    simp only [fcRead_apply, frequency]
  subst S1
  have hJ' : J = read0 := ContinuousLinearMap.ext hJ
  subst J
  have hsupport : tsupport χ ⊆ openBox := fun x hx => hU (hs hx).2
  obtain ⟨MX, MY, hMY, hzero, hfirst⟩ := buildCutoffMaps hχ hcχ hsupport
  obtain ⟨S, hS, hdefect⟩ := buildCutoffDefect hχ Aphys Aper Bper
    (fun j => (hAper j).continuous) (fun j x hx => hA j x (hs hx)) P hP MX MY hMY hzero hfirst
  obtain ⟨hcompact, hfinite⟩ := cutoffFiniteRank read0 S hApprox
  refine ⟨MX, MY, S, S.comp read0, hMY, hS, ?_, ?_, ?_, hdefect.symm, rfl, hcompact, hfinite, ?_⟩
  · exact fun u => ⟨hzero u, hfirst u⟩
  · intro u j
    cases j with
    | none =>
      change ∀ᵐ z ∂Haar4, physicalRead z ∉ tsupport χ → read0 (MX u) z = 0
      rw [hzero u]
      filter_upwards [hMY (read0 u)] with z hz hx
      rw [hz, image_eq_zero_of_notMem_tsupport hx, zero_smul]
    | some j =>
      change ∀ᵐ z ∂Haar4, physicalRead z ∉ tsupport χ → graphDerivative j (MX u) z = 0
      filter_upwards [hfirst u j] with z hz hx
      rw [hz, image_eq_zero_of_notMem_tsupport hx, cutoffDerivative_zero hx j,
        zero_smul, zero_smul, add_zero]
  · intro u
    change ∀ᵐ z ∂Haar4, physicalRead z ∉ tsupport χ → S (read0 u) z = 0
    filter_upwards [hS (read0 u)] with z hz hx
    simp only [hz, cutoffDerivative_zero hx, zero_smul, Finset.sum_const_zero]
  · intro Y _ _ out
    constructor
    · rw [← ContinuousLinearMap.comp_sub, hdefect]
    · exact hcompact.clm_comp out

end KnotHolonomy.ProofExecution20261113.OriginalASDPeriodicBodyCutoffHasItsActualRightCompactGraphDefect
