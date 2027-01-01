import SC28ComplexPairingHomological

/-! Arbitrary-complex scalar pairing comparison.  The homological form
is the independently defined original PD11 inverse / PD12 FIRST form.
The proof reduces only finitely many values on the original fundamental
cycle to closed rational coordinate cocycles; it assumes no tensor-span
or finite-dimensionality assertion for arbitrary complex cohomology. -/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct BigOperators

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
open KnotHolonomy.FullContracts20261013.FloerObjects
open KnotHolonomy.ContractRevision20261109 SourceEndpointContracts
open DG01 CurrentCoefficients P029SC28.ComplexCap
attribute [local instance] complexRatModule complexRatTower

def coordinateClass (P : TopPair.{0}) (a : QValueCochain P 2)
    (ha : (rationalRel P).d 3 2 ≫ a = 0) (i : ScalarIndex) :=
  DG01.RationalCap.relCoclass P (rationalCoordinate P 2 a i) (rationalCoordinate_closed P a ha i)

variable (x : TargetSpectralPoint) (d : SourceWorkingDisk x) (n : ℕ) (hn : 0 < n)

theorem independent_Q_Z_sum_left {ι : Type*} (S : Finset ι)
    (f : ι → P029SC28.Homological x d n) (v : P029SC28.Homological x d n) :
    P029SC28.Q_Z x d n hn (∑ i ∈ S, f i) v =
      ∑ i ∈ S, P029SC28.Q_Z x d n hn (f i) v := by
  simp only [P029SC28.Q_Z, map_sum, LinearMap.sum_apply]

theorem independent_Q_Z_sum_right {ι : Type*} (S : Finset ι)
    (u : P029SC28.Homological x d n) (f : ι → P029SC28.Homological x d n) :
    P029SC28.Q_Z x d n hn u (∑ i ∈ S, f i) =
      ∑ i ∈ S, P029SC28.Q_Z x d n hn u (f i) := by
  simp only [P029SC28.Q_Z, map_sum]

def finiteScalar
    (a b : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ b = 0)
    (S : Finset ScalarIndex) : ℂ :=
  ∑ i ∈ S, ∑ j ∈ S, star (scalarBasis i) * scalarBasis j *
    (PD12.originalPhysicalCupPairing x d n hn
      (coordinateClass _ a ha i) (coordinateClass _ b hb j) : ℂ)

theorem finite_homological_scalar
    (a b : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ b = 0)
    (S : Finset ScalarIndex) :
    P029SC28.Q_Z x d n hn
      (capValue x d n hn (partialCochain _ 2 a S) (partialCochain_closed _ a ha S))
      (capValue x d n hn (partialCochain _ 2 b S) (partialCochain_closed _ b hb S)) =
      finiteScalar x d n hn a b ha hb S := by
  rw [capValue_partial x d n hn a ha S, capValue_partial x d n hn b hb S,
    independent_Q_Z_sum_left]
  unfold finiteScalar
  apply Finset.sum_congr rfl
  intro i hi
  rw [P029SC28.Q_Z_first_conjugation, independent_Q_Z_sum_right, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [P029SC28.Q_Z_second_linearity, P029SC28.Q_Z_D_Z, PD12.originalPhysicalHermitian_tmul]
  simp only [star_one, one_mul]
  change star (scalarBasis i) * (scalarBasis j *
    (PD12.originalPhysicalCupPairing x d n hn
      (coordinateClass _ a ha i) (coordinateClass _ b hb j) : ℂ)) = _
  exact (mul_assoc _ _ _).symm

theorem finite_cup_scalar
    (a b : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ b = 0)
    (S : Finset ScalarIndex) :
    cupValue (actualCapPair x d n hn) (PD12.originalPhysicalCycle x d n hn)
      (conjugateCochain _ 2 (partialCochain _ 2 a S)) (partialCochain _ 2 b S) =
      finiteScalar x d n hn a b ha hb S := by
  unfold cupValue
  rw [conjugateCochain_partial, partialCochain_sum]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  unfold finiteScalar
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change scalarBasis j * (star (scalarBasis i) *
    cupValue (actualCapPair x d n hn) (PD12.originalPhysicalCycle x d n hn)
      (castRational _ 2 (rationalCoordinate _ 2 a i))
      (castRational _ 2 (rationalCoordinate _ 2 b j))) = _
  rw [cupValue_castRational]
  have h := PD12.originalPhysicalCupPairing_representatives x d n hn
    (rationalCoordinate _ 2 a i) (rationalCoordinate _ 2 b j)
    (rationalCoordinate_closed _ a ha i) (rationalCoordinate_closed _ b hb j)
  rw [← h]
  simp only [coordinateClass, mul_assoc, mul_comm, mul_left_comm]

theorem finite_scalar_pairing
    (a b : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ b = 0)
    (S : Finset ScalarIndex) :
    P029SC28.Q_Z x d n hn
      (capValue x d n hn (partialCochain _ 2 a S) (partialCochain_closed _ a ha S))
      (capValue x d n hn (partialCochain _ 2 b S) (partialCochain_closed _ b hb S)) =
    cupValue (actualCapPair x d n hn) (PD12.originalPhysicalCycle x d n hn)
      (conjugateCochain _ 2 (partialCochain _ 2 a S)) (partialCochain _ 2 b S) :=
  (finite_homological_scalar x d n hn a b ha hb S).trans
    (finite_cup_scalar x d n hn a b ha hb S).symm

/-- The entire scalar connection on arbitrary complex closed inputs.
The two sides use one original relative fundamental class, and FIRST
conjugates only the first cochain.  Q_Z remains the independently built
homological form; no de Rham or pairing identity occurs in its definition. -/
theorem arbitrary_complex_scalar_pairing
    (a b : QValueCochain (actualCapPair x d n hn) 2)
    (ha : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ a = 0)
    (hb : (rationalRel (actualCapPair x d n hn)).d 3 2 ≫ b = 0) :
    P029SC28.Q_Z x d n hn (capValue x d n hn a ha) (capValue x d n hn b hb) =
      cupValue (actualCapPair x d n hn) (PD12.originalPhysicalCycle x d n hn)
        (conjugateCochain _ 2 a) b := by
  obtain ⟨S, hS⟩ := finite_reconstruction (actualCapPair x d n hn)
    (PD12.originalPhysicalCycle x d n hn) a b
  obtain ⟨hA, hB, hCup⟩ := hS S Finset.Subset.rfl
  have hca := capValue_of_capAt_eq x d n hn a (partialCochain _ 2 a S) ha
    (partialCochain_closed _ a ha S) hA
  have hcb := capValue_of_capAt_eq x d n hn b (partialCochain _ 2 b S) hb
    (partialCochain_closed _ b hb S) hB
  exact (congrArg₂ (P029SC28.Q_Z x d n hn) hca hcb).trans
    ((finite_scalar_pairing x d n hn a b ha hb S).trans hCup.symm)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.SC28ComplexPairing
