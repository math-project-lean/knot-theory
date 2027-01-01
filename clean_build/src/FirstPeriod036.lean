import K036PhysicalDiagonals
import PhysicalTargetBack
import SupportedDeck036
import MarkRelative036
import RegularRead036
import EvaluationCycle036
import DiagonalZero036
import OrderedClass036

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5800000
set_option synthInstance.maxHeartbeats 340000
set_option maxRecDepth 20000
set_option linter.unusedSectionVars false

namespace Knot036.Membrane

open CategoryTheory CategoryTheory.Limits Topology Set Function
open scoped BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open KnotHolonomy.FullContracts20261013 FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open KnotHolonomy.Geometry.SurfaceHomology
open KnotHolonomy.Topology.SingularLoopClass KnotHolonomy.Topology.SingularLoopNaturality
open KnotHolonomy.ProofContracts20261013.Classical
open DifferentialGeometry.Topology
open SourceCapBranchedCarrier SourceActualCapNormalCharts
open SourceCapFiniteLocalNormal SourceCapFiniteRepresentativeLocation SourceCapAngularSphereClass
open SourceCapSmallConePair SourceCapSignedGaussPairing001 SourcePinchedMayerNaturality001
open SourceOriginalCircleTorus001 SourceOriginalRationalTorus001
open SourceIntegralChainQInterface001 SourceOriginalClockProduct001
open SourceOriginalCubeFourClass001 SourceOriginalCubeMayerEvaluation001
open SourceOriginalCubeComplexEvaluation001 SourceAmbientLocalToSphereIso001
open SourceOriginalCubeSphereNormalization001 SourceSquarePositiveClockBoundary001
open SourceCapRawChartPair SourceSphereMembraneCycle001
open DG01 DG01.RationalCap CurrentCoefficients SC01 SC36P035

attribute [local implicit_reducible] SC01.OmegaC


variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (p : ℕ)

local notation "n₀" => (p+1:ℕ)
local notation "h₀" => (Nat.succ_pos p)
local notation "Vcc" => (↥(currentH2CObject (CapFilledCarrier x d n₀)))
local notation "T₀" => (show Vcc →ₗ[ℂ] Vcc from MP02.positiveDeckHom x d p)
local notation "avg₀" => (MP02.physicalFourierAverage x d p 1)
local notation "mm₀" => (MP01Port.actualAdjacentMembrane x d p)

private theorem functional_deck_pow (ρ : ℂ) (l : Vcc →ₗ[ℂ] ℂ)
    (h : ∀ v, l (T₀ v) = ρ * l v) (v : Vcc) (j : ℕ) :
    l ((T₀ ^ j) v) = ρ ^ j * l v := by
  induction j with
  | zero =>
    rw [pow_zero, pow_zero, one_mul] <;> rfl
  | succ j ih =>
    rw [pow_succ', pow_succ']
    change l (T₀ ((T₀ ^ j) v)) = (ρ * ρ ^ j) * l v
    rw [h, ih, mul_assoc]

theorem fixed_functional_zero (hp : 0 < p) (l : Vcc →ₗ[ℂ] ℂ)
    (h : ∀ v, l (T₀ v) = l v) : l = 0 := by
  apply LinearMap.ext
  intro v
  change l v = 0
  have hpow (j : ℕ) : l ((T₀ ^ j) v) = l v := by
    simpa only [one_pow, one_mul] using
      functional_deck_pow x d p 1 l (fun w => (h w).trans (one_mul (l w)).symm) v j
  have havg : l (avg₀ v) = 0 := by rw [avg_all x d p hp, map_zero]
  have hn : (p:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_pos p).ne'
  rw [avg_eq] at havg
  simpa only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, hpow,
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_add,
    Nat.cast_one, smul_smul, inv_mul_cancel₀ hn, one_smul] using havg

theorem first_functional_periods (hp : 0 < p) (ρ : ℂ) :
    ∃ c : Fin 2 → Vcc, ∀ l : Vcc →ₗ[ℂ] ℂ,
      (∀ v, l (T₀ v) = ρ * l v) → (∀ i, l (c i) = 0) → l = 0 := by
  let c : Fin 2 → Vcc := fun i => mm₀ ⟨1, by omega⟩ i
  refine ⟨c, ?_⟩
  intro l h hfirst
  have hmembrane (j : Fin n₀) (hj : 0 < j.val) (i : Fin 2) : l (mm₀ j i) = 0 := by
    let r := j.val - 1
    have hr : r < p := by dsimp [r]; omega
    have horbit : (T₀ ^ r) (c i) = mm₀ j i := by
      have hx := MP02.actual_first_membrane_orbit x d p hp i r hr
      have he : (⟨r+1, by omega⟩ : Fin n₀) = j := Fin.ext (Nat.sub_add_cancel hj)
      rw [he] at hx
      exact hx
    rw [← horbit, functional_deck_pow x d p ρ l h, hfirst i, mul_zero]
  apply LinearMap.ext
  intro v
  change l v = 0
  let z := MP01Port.actualComplexAdjacentCoordinates x d p v
  rw [← MP01Port.actualCap_adjacent_expansion x d p v, map_sum]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  rw [map_sum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [map_smul]
  by_cases hj : 0 < j.val
  · rw [hmembrane j hj i, smul_zero]
  have he : j = ⟨0,h₀⟩ := Fin.ext (show j.val = 0 by omega)
  have hz : z.val ⟨0,h₀⟩ = (fun _ => (0:ℂ)) := z.property
  have hv : (z.val j) i = 0 := by rw [he, hz]
  exact (congrArg (fun t : ℂ => t • l (mm₀ j i)) hv).trans (zero_smul _ _)

theorem prove_detect {C F V : Type*} [AddCommGroup C] [Module ℂ C]
    [AddCommGroup F] [Module ℂ F] [AddCommGroup V] [Module ℂ V]
    (q : C →ₛₗ[starRingEnd ℂ] (F →ₗ[ℂ] ℂ)) (u : (Fin 2 → ℂ) →ₗ[ℂ] C)
    (d : (Fin 2 → ℂ) →ₗ[ℂ] F) (h : ∀ v, v ≠ 0 → 0 < (q (u v) (d v)).re)
    (T : F →ₗ[ℂ] F) (e : F →ₗ[ℂ] (Fin 2 → ℂ)) (ρ : ℂ)
    (he : ∀ y, T y = ρ • y → e y = 0 → y = 0) (hd : ∀ v, T (d v) = ρ • d v)
    (y : F) (hy : T y = ρ • y) (hz : ∀ v, (q (u v) y).re = 0) : y = 0 := by
  classical
  let P : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ) := e.comp d
  have hker (v : Fin 2 → ℂ) (hv : P v = 0) : v = 0 := by
    have hdv : d v = 0 := he (d v) (hd v) hv
    by_contra hne
    exact (lt_irrefl (0 : ℝ)) (by simpa only [hdv, map_zero, Complex.zero_re] using h v hne)
  have hinj : Function.Injective P := by
    intro a b hab
    have hsub : P (a - b) = 0 := by rw [map_sub, hab, sub_self]
    exact sub_eq_zero.mp (hker (a - b) hsub)
  have hsurj : Function.Surjective P :=
    (LinearMap.injective_iff_surjective (f := P)).mp hinj
  obtain ⟨v, hv⟩ := hsurj (e y)
  change e (d v) = e y at hv
  have hsub : y - d v = 0 := by
    apply he
    · rw [map_sub, hy, hd, smul_sub]
    · rw [map_sub, hv, sub_self]
  have hyv : y = d v := sub_eq_zero.mp hsub
  have hv0 : v = 0 := by
    by_contra hne
    have hzero : (q (u v) (d v)).re = 0 := by rw [← hyv, hz]
    exact (ne_of_gt (h v hne)) hzero
  rw [hyv, hv0, map_zero]

#print axioms fixed_functional_zero
#print axioms first_functional_periods
#print axioms prove_detect

end Knot036.Membrane
end
