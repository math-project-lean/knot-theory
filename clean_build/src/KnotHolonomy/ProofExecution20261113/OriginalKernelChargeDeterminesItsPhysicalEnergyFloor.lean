import KnotHolonomy.ProofExecution20261113.OriginalNonidentityCharacterForcesBothActualChargeWeightsNonnegative
import KnotHolonomy.ProofExecution20261113.OriginalIntrinsicLineCurvatureGivesTheActualSignedWindingMass

noncomputable section
open Set Module MeasureTheory KnotHolonomy.ProofExecution20261113
open scoped BigOperators MeasureTheory ENNReal Matrix InnerProductSpace _root_.Topology
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxRecDepth 4096
set_option maxHeartbeats 7500000

namespace KnotHolonomy.ProofExecution20261113.OriginalKernelChargeDeterminesItsPhysicalEnergyFloor

universe u

private def recordBoundary (label : String) : IO Unit :=
  IO.eprintln ("B922:" ++ label ++ ":NOT_PASS")

#eval recordBoundary "ORIGINAL_COMPLEX_DIMENSION_AND_CHARACTER_BEGIN"

theorem the_original_kernel_charge_determines_its_physical_energy_floor :
∀ (ν ell : ℕ), 0 < 2 * ell → 2 * ell < ν →
  let n := 2 * ν;
  let ζ := Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (n : ℂ));
  let band : Finset (ZMod n) :=
    (Finset.range (2 * ell)).image (fun j : ℕ =>
      (((-(2 * ell : ℤ) + 1 + 2 * (j : ℤ)) : ℤ) : ZMod n));
  ∀ (k m : ℤ) (V : Type u) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (rep : Representation ℂ (Multiplicative (ZMod n)) V),
    let S := S4StereographicMetric.S4;
    let Axis := ↥RoundS4CyclicGeometry.axis;
    let E2 := EuclideanSpace ℝ (Fin 2);
    let E4 := S4StereographicMetric.E4;
    let emb := fun x : E2 => (!₂[x 0,x 1,0,0] : E4);
    letI : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace;
    letI : BorelSpace S := S4RoundVolume.borelSpace;
    let μ := S4RoundVolume.roundVolume;
    ∀ (axisChart : E2 → Axis) (upDensity : S → ℂ) (lineCurvature : Axis → ℂ),
      (∀ x : E2, (axisChart x : S) = S4StereographicMetric.sphereMap false (emb x)) →
      Measurable axisChart →
      let area := Measure.map axisChart ((volume : Measure E2).withDensity
        (fun x => ENNReal.ofReal ((S4StereographicMetric.conformalFactor (emb x))^2)));
      let cover := (1 / (8 * (Real.pi : ℂ)^2)) * (∫ p, upDensity p ∂μ);
      let lineMass := (Complex.I / (2 * (Real.pi : ℂ))) * (∫ p, lineCurvature p ∂area);
      (finrank ℂ V : ℂ) = cover →
      cover = (ν : ℂ) * (k : ℂ) + 2 * (ell : ℂ) * (m : ℂ) →
      lineMass = (m : ℂ) →
      rep (Multiplicative.ofAdd (ν : ZMod n)) = -(LinearMap.id : V →ₗ[ℂ] V) →
      (∀ r : ℕ, 0 < r → r < ν →
        let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ);
        LinearMap.trace ℂ V (rep (Multiplicative.ofAdd (r : ZMod n))) =
          lineMass * ((Real.sin ((ell : ℝ) * θ) : ℂ) / (Real.sin (θ / 2) : ℂ))) →
      let κ := cover.re / (ν : ℝ);
      let w := (ell : ℝ) / (ν : ℝ);
      let floor := min (1 - 2 * w) (2 * w);
      (finrank ℂ V : ℤ) = (ν : ℤ) * k + (2 * ell : ℤ) * m ∧
      κ = (k : ℝ) + 2 * w * (m : ℝ) ∧
      (∀ q : ZMod n,
        let T := rep (Multiplicative.ofAdd (1 : ZMod n));
        let W := LinearMap.ker (T - (ζ ^ q.val) • (LinearMap.id : V →ₗ[ℂ] V));
        (finrank ℂ W : ℤ) = if q ∈ band then k + m else if Odd q.val then k else 0) ∧
      0 ≤ k ∧ 0 ≤ k + m ∧
      0 ≤ κ ∧ 0 < floor ∧
      (κ = 0 ↔ finrank ℂ V = 0) ∧
      (0 < κ → floor ≤ κ) ∧
      (κ < floor → κ = 0 ∧ finrank ℂ V = 0) ∧
      ∀ Eext : ℝ, Eext = (4 * Real.pi ^ 2) * κ →
        (0 < Eext → (4 * Real.pi ^ 2) * floor ≤ Eext) ∧
        (Eext < (4 * Real.pi ^ 2) * floor → Eext = 0 ∧ finrank ℂ V = 0)
:= by
  intro ν ell hell hbound n ζ band k m V _ _ _ rep S Axis E2 E4 emb
  let _ : MeasurableSpace S := S4RoundVolume.borelMeasurableSpace
  let _ : BorelSpace S := S4RoundVolume.borelSpace
  intro μ axisChart upDensity lineCurvature _hChart _hMeas area cover lineMass
    hRank hCover hLine hGenerator hTrace κ w floor
  have hRankComplex : (finrank ℂ V : ℂ) = (ν : ℂ) * (k : ℂ) + 2 * (ell : ℂ) * (m : ℂ) :=
    hRank.trans hCover
  have hRankInt : (finrank ℂ V : ℤ) = (ν : ℤ) * k + (2 * ell : ℤ) * m := by
    exact_mod_cast hRankComplex
  have hTraceCast (r : ℕ) (hr : 0 < r) (hrν : r < ν) :
      let θ := 2 * Real.pi * (r : ℝ) / (ν : ℝ)
      LinearMap.trace ℂ V (rep (Multiplicative.ofAdd (r : ZMod n))) =
        (m : ℂ) * ((Real.sin ((ell : ℝ) * θ) : ℂ) / (Real.sin (θ / 2) : ℂ)) := by
    simpa only [hLine] using hTrace r hr hrν
  obtain ⟨hWeight, hk, hkm, hFloorDim⟩ :=
    OriginalNonidentityCharacterForcesBothActualChargeWeightsNonnegative.the_original_nonidentity_character_forces_both_actual_charge_weights_nonnegative
      ν ell hell hbound k m V rep hRankInt hGenerator hTraceCast
  have hν : (0 : ℝ) < (ν : ℝ) := by
    exact_mod_cast (show 0 < ν by omega)
  have hellR : (0 : ℝ) < 2 * (ell : ℝ) := by exact_mod_cast hell
  have hboundR : (2 : ℝ) * (ell : ℝ) < (ν : ℝ) := by exact_mod_cast hbound
  have hRankRe : cover.re = (finrank ℂ V : ℝ) := by
    simpa using (congrArg Complex.re hRank).symm
  have hChargeRe : cover.re = (ν : ℝ) * (k : ℝ) + 2 * (ell : ℝ) * (m : ℝ) := by
    simpa [Complex.mul_re] using congrArg Complex.re hCover
  have hκDimension : κ = (finrank ℂ V : ℝ) / (ν : ℝ) := by
    dsimp only [κ]
    rw [hRankRe]
  have hκCharge : κ = (k : ℝ) + 2 * w * (m : ℝ) := by
    dsimp only [κ, w]
    rw [hChargeRe]
    field_simp [hν.ne']
  have hWeightPos : 0 < 2 * w := by
    dsimp only [w]
    rw [← mul_div_assoc]
    exact div_pos hellR hν
  have hWeightSmall : 2 * w < 1 := by
    dsimp only [w]
    rw [← mul_div_assoc]
    exact (div_lt_iff₀ hν).2 (by simpa using hboundR)
  have hFloor : 0 < floor := lt_min (sub_pos.mpr hWeightSmall) hWeightPos
  have hκNonneg : 0 ≤ κ := by
    rw [hκDimension]
    exact div_nonneg (Nat.cast_nonneg _) hν.le
  have hκZero : κ = 0 ↔ finrank ℂ V = 0 := by
    rw [hκDimension, div_eq_iff hν.ne', zero_mul]
    exact Nat.cast_eq_zero
  have hκFloor (hκ : 0 < κ) : floor ≤ κ := by
    have hDim : 0 < finrank ℂ V := Nat.pos_of_ne_zero
      (fun h => (ne_of_gt hκ) (hκZero.mpr h))
    rw [hκCharge]
    exact hFloorDim hDim
  have hκGap (h : κ < floor) : κ = 0 ∧ finrank ℂ V = 0 := by
    have hz : κ = 0 := le_antisymm (le_of_not_gt (fun hp => (not_le_of_gt h) (hκFloor hp))) hκNonneg
    exact ⟨hz, hκZero.mp hz⟩
  refine ⟨hRankInt, hκCharge, hWeight, hk, hkm, hκNonneg, hFloor, hκZero, hκFloor, hκGap, ?_⟩
  intro Eext hEext
  have hscale : 0 < 4 * Real.pi ^ 2 := by positivity
  rw [hEext]
  constructor
  · intro hpos
    exact mul_le_mul_of_nonneg_left (hκFloor (pos_of_mul_pos_right hpos hscale.le)) hscale.le
  · intro hsmall
    have hsmallκ : κ < floor := by
      apply lt_of_not_ge
      intro h
      exact (not_le_of_gt hsmall) (mul_le_mul_of_nonneg_left h hscale.le)
    obtain ⟨hz, hdim⟩ := hκGap hsmallκ
    exact ⟨by rw [hz, mul_zero], hdim⟩

#eval recordBoundary "SAME_WEIGHT_MULTIPLICITIES_AND_BOTH_FLOORS_END"

end KnotHolonomy.ProofExecution20261113.OriginalKernelChargeDeterminesItsPhysicalEnergyFloor

#eval IO.eprintln "B922:SOURCE_EOF:NOT_PASS"

