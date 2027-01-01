import P053E27Core
import P053FunctionalAssembly

/-! Same-value E27 supply to the G04 assembly interface. G01--G03 retain
ownership of the original localization/reconstruction maps and their bounds.
This module constructs each gained chart value by the proved E23--E26 call,
then proves the sequence norm and distribution identity for that very family. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function MeasureTheory
open scoped Topology BigOperators ContDiff Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 P038.Cutoffs P038.SignedFourier

namespace P053.E27Family
universe u
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {ι : Type*} {r : ℕ}
  (chart : ι → A.Chart) (K : ι → Set A.Model)
  (c : ∀ j, NestedCutoffs A (chart j) (K j))
  (C : ι → Fin A.dimension → A.Model → P046.Composition.RealMat r)
  (hC : ∀ j a, ContDiffOn ℝ ∞ (C j a) (A.domain (chart j)))
  (hInv : ∀ j, ∀ x ∈ A.domain (chart j), ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients (C j)) x ξ).det)
  (Z : ι → A.Model → P046.Composition.RealMat r)
  (hZ : ∀ j, ContDiffOn ℝ ∞ (Z j) (A.domain (chart j)))

abbrev Charts (s : ℤ) := lp (fun _ : ι => Chart A.dimension r s) 2

def values (s : ℤ) (w f : Charts (A := A) (ι := ι) (r := r) s) :
    ι → Chart A.dimension r (s+1) :=
  fun j => P053.E27.localizedValue (c j) (C j) (hC j) (hInv j) (Z j) (hZ j)
    s (w j) (f j)

theorem values_bound (s : ℤ) (w f : Charts (A := A) (ι := ι) (r := r) s)
    (B : ℝ) (hB : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ B) (j : ι) :
    ‖values chart K c C hC hInv Z hZ s w f j‖ ≤ B * (‖f j‖+‖w j‖) :=
  (P053.E27.localizedValue_bound (c j) (C j) (hC j) (hInv j) (Z j) (hZ j)
    s (w j) (f j)).trans
    (mul_le_mul_of_nonneg_right (hB j) (add_nonneg (norm_nonneg _) (norm_nonneg _)))

def family (s : ℤ) (w f : Charts (A := A) (ι := ι) (r := r) s)
    (B : ℝ) (hB : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ B) : Charts (A := A) (ι := ι) (r := r) (s+1) :=
  P053.HilbertAssembly.family f w (values chart K c C hC hInv Z hZ s w f) B
    (values_bound chart K c C hC hInv Z hZ s w f B hB)

@[simp] theorem family_apply (s : ℤ) (w f : Charts (A := A) (ι := ι) (r := r) s)
    (B : ℝ) (hB : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ B) (j : ι) :
    family chart K c C hC hInv Z hZ s w f B hB j =
      P053.E27.localizedValue (c j) (C j) (hC j) (hInv j) (Z j) (hZ j)
        s (w j) (f j) := rfl

theorem component_distribution (s : ℤ) (w f : Charts (A := A) (ι := ι) (r := r) s)
    (B : ℝ) (hB : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ B)
    (hgraph : ∀ j, P053.E27.OriginalGraph (c j) (C j) (hC j) (Z j) (hZ j) s (w j) (f j))
    (j : ι) (g : P046.SignedTests.Test A.dimension r) :
    P046.SignedTests.distribution A.dimension r (s+1)
      (family chart K c C hC hInv Z hZ s w f B hB j) g =
        P046.SignedTests.distribution A.dimension r s
          ((c j).inner.signedMultiplier r s (w j)) g :=
  P053.E27.localizedValue_distribution (c j) (C j) (hC j) (hInv j) (Z j) (hZ j)
    s (w j) (f j) (hgraph j) g

theorem family_norm (s : ℤ) (w f : Charts (A := A) (ι := ι) (r := r) s)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ B) :
    ‖family chart K c C hC hInv Z hZ s w f B hB‖ ≤ B * (‖f‖+‖w‖) :=
  P053.HilbertAssembly.family_norm f w _ B hB0 _

/-- An explicit finite sum of the already specified finite-jet constants.
No new chosen elliptic constant is used for a compact atlas. -/
def finiteConstant [Fintype ι] (s : ℤ) : ℝ :=
  ∑ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j) (Z j) (hZ j) s

theorem finiteConstant_nonneg [Fintype ι] (s : ℤ) :
    0 ≤ finiteConstant chart K c C hC hInv Z hZ s :=
  Finset.sum_nonneg (fun j _ => P053.E27.localConstant_nonneg (c j) (C j)
    (hC j) (hInv j) (Z j) (hZ j) s)

theorem le_finiteConstant [Fintype ι] (s : ℤ) (j : ι) :
    P053.E27.localConstant (c j) (C j) (hC j) (hInv j) (Z j) (hZ j) s ≤
      finiteConstant chart K c C hC hInv Z hZ s := by
  classical
  exact Finset.single_le_sum (fun a _ => P053.E27.localConstant_nonneg (c a) (C a)
    (hC a) (hInv a) (Z a) (hZ a) s) (Finset.mem_univ j)

section Receiver
variable {H U F T : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]
  [NormedAddCommGroup U] [NormedAddCommGroup F]

def assembled (s : ℤ) (w f : Charts (A := A) (ι := ι) (r := r) s)
    (B : ℝ) (hB : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ B)
    (R : Charts (A := A) (ι := ι) (r := r) (s+1) →L[ℝ] H) : H :=
  R (family chart K c C hC hInv Z hZ s w f B hB)

/-- G04 receives these precise E27 values, and its G01--G03 maps and bounds.
The numerical constant is the original stated sqrt(2) A C Btilde. -/
theorem assembled_bound (s : ℤ) (w f : Charts (A := A) (ι := ι) (r := r) s)
    (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ B)
    (R : Charts (A := A) (ι := ι) (r := r) (s+1) →L[ℝ] H)
    (Aout Btilde : ℝ) (hAout : 0 ≤ Aout) (hBt : 0 ≤ Btilde) (hR : ‖R‖ ≤ Aout)
    (u : U) (Pu : F) (hw : ‖w‖ ≤ Btilde*‖u‖) (hf : ‖f‖ ≤ Btilde*‖Pu‖) :
    ‖assembled chart K c C hC hInv Z hZ s w f B hB R‖ ≤
      (Real.sqrt 2 * Aout * B * Btilde) * (‖Pu‖+‖u‖) :=
  P053.HilbertAssembly.reconstruct_bound R Aout B Btilde hAout hB0 hBt hR
    u Pu f w _ (values_bound chart K c C hC hInv Z hZ s w f B hB) hf hw

/-- The reconstruction law is applied to the actual family, and E27 changes
only its Sobolev order. Each summand remains the same original distribution. -/
theorem assembled_distribution (s : ℤ) (w f : Charts (A := A) (ι := ι) (r := r) s)
    (B : ℝ) (hB : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ B)
    (hgraph : ∀ j, P053.E27.OriginalGraph (c j) (C j) (hC j) (Z j) (hZ j) s (w j) (f j))
    (R : Charts (A := A) (ι := ι) (r := r) (s+1) →L[ℝ] H)
    (readback : H → T → ℝ) (test : T → ι → P046.SignedTests.Test A.dimension r)
    (hR : ∀ v φ, readback (R v) φ =
      ∑' j, P046.SignedTests.distribution A.dimension r (s+1) (v j) (test φ j))
    (original : T → ℝ)
    (hpartition : ∀ φ, (∑' j, P046.SignedTests.distribution A.dimension r s
      ((c j).inner.signedMultiplier r s (w j)) (test φ j)) = original φ)
    (φ : T) : readback (assembled chart K c C hC hInv Z hZ s w f B hB R) φ = original φ := by
  rw [assembled,hR,← hpartition φ]
  apply tsum_congr
  intro j
  exact component_distribution chart K c C hC hInv Z hZ s w f B hB hgraph j (test φ j)

end Receiver
end P053.E27Family


/-! G04's original receiving interface, with physical I03 completions and
I04 distribution duals. G01/G02 supply their actual maps and distribution
readbacks, and G03 supplies its stated enlarged-localization bound. The
elliptic representative is produced here by the same E27 call. No regularity
or elliptic estimate for the input distribution is a field of this interface. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
open Set Function MeasureTheory
open scoped ContDiff Topology BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeSobolevCompletion NativeEuclideanL2 P038.Cutoffs P038.SignedFourier

namespace P053.PhysicalSigned
variable {D : Type*} [AddCommGroup D] [Module ℝ D]
  (F : ℕ → PreInnerProductSpace.Core ℝ D)

def Carrier : ℤ → Type _
  | .ofNat m => completedCore (F m)
  | .negSucc m => StrongDual ℝ (completedCore (F (m+1)))

instance carrierNormedAddCommGroup (s : ℤ) : NormedAddCommGroup (Carrier F s) := by
  cases s <;> dsimp [Carrier] <;> infer_instance
instance carrierNormedSpace (s : ℤ) : NormedSpace ℝ (Carrier F s) := by
  cases s <;> dsimp [Carrier] <;> infer_instance
instance carrierComplete (s : ℤ) : CompleteSpace (Carrier F s) := by
  cases s <;> dsimp [Carrier] <;> infer_instance

def distribution (down : ∀ m, completedCore (F m) →L[ℝ] completedCore (F 0)) :
    (s : ℤ) → Carrier F s → D → ℝ
  | .ofNat m, u, φ => inner ℝ (down m u) (coreInsertion (F 0) φ)
  | .negSucc m, u, φ =>
      (show StrongDual ℝ (completedCore (F (m+1))) from u) (coreInsertion (F (m+1)) φ)

theorem positive_core_distribution
    (down : ∀ m, completedCore (F m) →L[ℝ] completedCore (F 0))
    (hdown : ∀ m a, down m (coreInsertion (F m) a) = coreInsertion (F 0) a)
    (m : ℕ) (a φ : D) :
    distribution F down (m : ℤ) (coreInsertion (F m) a) φ = (F 0).inner a φ := by
  change inner ℝ (down m (coreInsertion (F m) a)) (coreInsertion (F 0) φ) = _
  rw [hdown,coreInsertion_inner]

theorem negative_distribution
    (down : ∀ m, completedCore (F m) →L[ℝ] completedCore (F 0))
    (m : ℕ) (u : StrongDual ℝ (completedCore (F (m+1)))) (φ : D) :
    distribution F down (.negSucc m) u φ = u (coreInsertion (F (m+1)) φ) := rfl

end P053.PhysicalSigned

namespace P053.G04
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {ι : Type v} {r : ℕ}
  (chart : ι → A.Chart) (K : ι → Set A.Model)
  (c : ∀ j, NestedCutoffs A (chart j) (K j))
  (C : ι → Fin A.dimension → A.Model → P046.Composition.RealMat r)
  (hC : ∀ j a, ContDiffOn ℝ ∞ (C j a) (A.domain (chart j)))
  (hInv : ∀ j, ∀ x ∈ A.domain (chart j), ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients (C j)) x ξ).det)
  (Z : ι → A.Model → P046.Composition.RealMat r)
  (hZ : ∀ j, ContDiffOn ℝ ∞ (Z j) (A.domain (chart j)))
  {D T : Type w} [AddCommGroup D] [Module ℝ D] [AddCommGroup T] [Module ℝ T]
  (FS : ℕ → PreInnerProductSpace.Core ℝ D)
  (FT : ℕ → PreInnerProductSpace.Core ℝ T)
  (down : ∀ m, completedCore (FS m) →L[ℝ] completedCore (FS 0))

local notation "PD" => P053.PhysicalSigned.distribution FS down

/-- Precisely the maps and conclusions owned by G01--G03, on the fixed
physical completions. The test family is the actual T_j(χ_j φ) supplied
by I06; a geometric specialization fixes its literal source-field formula. -/
structure ReceivingData (s : ℤ) where
  sourceOuter : (P053.PhysicalSigned.Carrier FS s) →L[ℝ] (P053.E27Family.Charts (A := A) (ι := ι) (r := r) s)
  targetOuter : (P053.PhysicalSigned.Carrier FT s) →L[ℝ] (P053.E27Family.Charts (A := A) (ι := ι) (r := r) s)
  sourceChi : (P053.PhysicalSigned.Carrier FS s) →L[ℝ] (P053.E27Family.Charts (A := A) (ι := ι) (r := r) s)
  reconstruct : (P053.E27Family.Charts (A := A) (ι := ι) (r := r) s) →L[ℝ] (P053.PhysicalSigned.Carrier FS s)
  reconstructNext : (P053.E27Family.Charts (A := A) (ι := ι) (r := r) (s+1)) →L[ℝ] (P053.PhysicalSigned.Carrier FS (s+1))
  tests : D → ι → P046.SignedTests.Test A.dimension r
  chi_from_outer : ∀ u j, sourceChi u j =
    (c j).inner.signedMultiplier r s (sourceOuter u j)
  reconstruct_localize : reconstruct.comp sourceChi = ContinuousLinearMap.id ℝ ((P053.PhysicalSigned.Carrier FS s))
  reconstruct_distribution : ∀ v φ, PD s (reconstruct v) φ =
    ∑' j, P046.SignedTests.distribution A.dimension r s (v j) (tests φ j)
  reconstructNext_distribution : ∀ v φ, PD (s+1) (reconstructNext v) φ =
    ∑' j, P046.SignedTests.distribution A.dimension r (s+1) (v j) (tests φ j)
  Aout : ℝ
  Aout_nonneg : 0 ≤ Aout
  reconstructNext_bound : ‖reconstructNext‖ ≤ Aout
  Btilde : ℝ
  Btilde_nonneg : 0 ≤ Btilde
  sourceOuter_bound : ∀ u, ‖sourceOuter u‖ ≤ Btilde * ‖u‖
  targetOuter_bound : ∀ f, ‖targetOuter f‖ ≤ Btilde * ‖f‖

variable (s : ℤ) (G : ReceivingData chart K c FS FT down s)

theorem original_partition_distribution (u : (P053.PhysicalSigned.Carrier FS s)) (φ : D) :
    (∑' j, P046.SignedTests.distribution A.dimension r s
      ((c j).inner.signedMultiplier r s (G.sourceOuter u j)) (G.tests φ j)) = PD s u φ := by
  have h := congrArg (fun L : (P053.PhysicalSigned.Carrier FS s) →L[ℝ] (P053.PhysicalSigned.Carrier FS s) => L u) G.reconstruct_localize
  have hd := G.reconstruct_distribution (G.sourceChi u) φ
  rw [show G.reconstruct (G.sourceChi u) = u from h] at hd
  exact (tsum_congr (fun j => congrArg
    (fun v => P046.SignedTests.distribution A.dimension r s v (G.tests φ j))
    (G.chi_from_outer u j).symm)).trans hd.symm

def actualValue (u : (P053.PhysicalSigned.Carrier FS s)) (Pu : (P053.PhysicalSigned.Carrier FT s)) (Clocal : ℝ)
    (hlocal : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ Clocal) : (P053.PhysicalSigned.Carrier FS (s+1)) :=
  P053.E27Family.assembled chart K c C hC hInv Z hZ s
    (G.sourceOuter u) (G.targetOuter Pu) Clocal hlocal G.reconstructNext

theorem actualValue_distribution (u : (P053.PhysicalSigned.Carrier FS s)) (Pu : (P053.PhysicalSigned.Carrier FT s)) (Clocal : ℝ)
    (hlocal : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ Clocal)
    (hgraph : ∀ j, P053.E27.OriginalGraph (c j) (C j) (hC j) (Z j) (hZ j) s
      (G.sourceOuter u j) (G.targetOuter Pu j)) (φ : D) :
    PD (s+1) (actualValue chart K c C hC hInv Z hZ FS FT down s G u Pu Clocal hlocal) φ =
      PD s u φ :=
  P053.E27Family.assembled_distribution chart K c C hC hInv Z hZ s
    (G.sourceOuter u) (G.targetOuter Pu) Clocal hlocal hgraph G.reconstructNext
    (PD (s+1)) G.tests G.reconstructNext_distribution (PD s u)
    (original_partition_distribution chart K c FS FT down s G u) φ

theorem actualValue_bound (u : (P053.PhysicalSigned.Carrier FS s)) (Pu : (P053.PhysicalSigned.Carrier FT s)) (Clocal : ℝ) (hClocal : 0 ≤ Clocal)
    (hlocal : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ Clocal) :
    ‖actualValue chart K c C hC hInv Z hZ FS FT down s G u Pu Clocal hlocal‖ ≤
      (Real.sqrt 2 * G.Aout * Clocal * G.Btilde) * (‖Pu‖+‖u‖) :=
  P053.E27Family.assembled_bound chart K c C hC hInv Z hZ s
    (G.sourceOuter u) (G.targetOuter Pu) Clocal hClocal hlocal G.reconstructNext
    G.Aout G.Btilde G.Aout_nonneg G.Btilde_nonneg G.reconstructNext_bound
    u Pu (G.sourceOuter_bound u) (G.targetOuter_bound Pu)

/-- The actual receiving call: the output value is R_(s+1) of the unchanged
E27 chart representatives, with the original physical distribution and K_s. -/
theorem actual_receiving_call (u : (P053.PhysicalSigned.Carrier FS s)) (Pu : (P053.PhysicalSigned.Carrier FT s)) (Clocal : ℝ) (hClocal : 0 ≤ Clocal)
    (hlocal : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
      (Z j) (hZ j) s ≤ Clocal)
    (hgraph : ∀ j, P053.E27.OriginalGraph (c j) (C j) (hC j) (Z j) (hZ j) s
      (G.sourceOuter u j) (G.targetOuter Pu j)) :
    ∃ v : (P053.PhysicalSigned.Carrier FS (s+1)),
      v = G.reconstructNext (P053.E27Family.family chart K c C hC hInv Z hZ s
        (G.sourceOuter u) (G.targetOuter Pu) Clocal hlocal) ∧
      (∀ φ : D, PD (s+1) v φ = PD s u φ) ∧
      ‖v‖ ≤ (Real.sqrt 2 * G.Aout * Clocal * G.Btilde) * (‖Pu‖+‖u‖) :=
  ⟨actualValue chart K c C hC hInv Z hZ FS FT down s G u Pu Clocal hlocal, rfl,
    actualValue_distribution chart K c C hC hInv Z hZ FS FT down s G u Pu Clocal hlocal hgraph,
    actualValue_bound chart K c C hC hInv Z hZ FS FT down s G u Pu Clocal hClocal hlocal⟩

/-- For a finite original atlas its common local constant is constructed
from the explicit E27 finite-jet constants, without a new estimate premise. -/
theorem finite_receiving_call [Fintype ι] (u : (P053.PhysicalSigned.Carrier FS s)) (Pu : (P053.PhysicalSigned.Carrier FT s))
    (hgraph : ∀ j, P053.E27.OriginalGraph (c j) (C j) (hC j) (Z j) (hZ j) s
      (G.sourceOuter u j) (G.targetOuter Pu j)) :
    ∃ v : (P053.PhysicalSigned.Carrier FS (s+1)),
      (∀ φ : D, PD (s+1) v φ = PD s u φ) ∧
      ‖v‖ ≤ (Real.sqrt 2 * G.Aout *
        P053.E27Family.finiteConstant chart K c C hC hInv Z hZ s * G.Btilde) * (‖Pu‖+‖u‖) := by
  obtain ⟨v,_,hd,hb⟩ := actual_receiving_call chart K c C hC hInv Z hZ FS FT down s G u Pu
    (P053.E27Family.finiteConstant chart K c C hC hInv Z hZ s)
    (P053.E27Family.finiteConstant_nonneg chart K c C hC hInv Z hZ s)
    (P053.E27Family.le_finiteConstant chart K c C hC hInv Z hZ s) hgraph
  exact ⟨v,hd,hb⟩

end P053.G04



/-! Linearity of the actual E27 representative on an original linear graph
core. Uniqueness is proved on the unchanged real chart tests, so no
injectivity assumption on a later physical order-drop map is needed. -/
noncomputable section
set_option autoImplicit false
set_option maxErrors 1
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
open Set Function
open scoped ContDiff Topology BigOperators InnerProductSpace Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open P038.Cutoffs P038.SignedFourier

namespace P053.E27CoreLinear

local instance (d r : ℕ) : InnerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) :=
  InnerProductSpace.complexToReal
local instance (d r : ℕ) : InnerProductSpace ℝ (NativeFiniteFourier.realSpectrum d r) :=
  @Submodule.innerProductSpace ℝ (P038.FourierWeightedReal.Spectrum d r) _ _ _
    (NativeFiniteFourier.realSpectrum d r)

theorem distribution_smul (d r : ℕ) (s : ℤ) (t : ℝ) (u : Chart d r s)
    (g : P046.SignedTests.Test d r) :
    P046.SignedTests.distribution d r s (t • u) g =
      t * P046.SignedTests.distribution d r s u g := by
  simp only [P046.SignedTests.distribution_apply,map_smul]
  exact real_inner_smul_left (coordinates d r s u)
    (P046.SignedTests.testCoordinates d r (-s) g) t

universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model} {r : ℕ}
  (c : NestedCutoffs A i K)
  (C : Fin A.dimension → A.Model → P046.Composition.RealMat r)
  (hC : ∀ j, ContDiffOn ℝ ∞ (C j) (A.domain i))
  (hInv : ∀ x ∈ A.domain i, ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients C) x ξ).det)
  (Z : A.Model → P046.Composition.RealMat r)
  (hZ : ContDiffOn ℝ ∞ Z (A.domain i))
  {D : Type v} [AddCommGroup D] [Module ℝ D]
  (s : ℤ) (U F : D →ₗ[ℝ] Chart A.dimension r s)
  (hgraph : ∀ a, P053.E27.OriginalGraph c C hC Z hZ s (U a) (F a))

def gain : D →ₗ[ℝ] Chart A.dimension r (s+1) where
  toFun a := P053.E27.localizedValue c C hC hInv Z hZ s (U a) (F a)
  map_add' a b := by
    apply P046.SignedTests.distribution_injective A.dimension r (s+1)
    ext g
    rw [P053.E27.localizedValue_distribution c C hC hInv Z hZ s _ _ (hgraph (a+b)),
      P053.E26.distribution_add,
      P053.E27.localizedValue_distribution c C hC hInv Z hZ s _ _ (hgraph a),
      P053.E27.localizedValue_distribution c C hC hInv Z hZ s _ _ (hgraph b),
      map_add,map_add,P053.E26.distribution_add]
  map_smul' t a := by
    apply P046.SignedTests.distribution_injective A.dimension r (s+1)
    ext g
    rw [P053.E27.localizedValue_distribution c C hC hInv Z hZ s _ _ (hgraph (t • a)),
      distribution_smul,
      P053.E27.localizedValue_distribution c C hC hInv Z hZ s _ _ (hgraph a),
      map_smul,map_smul,distribution_smul]
    rfl

theorem gain_distribution (a : D) (g : P046.SignedTests.Test A.dimension r) :
    P046.SignedTests.distribution A.dimension r (s+1)
      (gain c C hC hInv Z hZ s U F hgraph a) g =
      P046.SignedTests.distribution A.dimension r s (c.inner.signedMultiplier r s (U a)) g :=
  P053.E27.localizedValue_distribution c C hC hInv Z hZ s (U a) (F a) (hgraph a) g

theorem gain_bound (a : D) :
    ‖gain c C hC hInv Z hZ s U F hgraph a‖ ≤
      P053.E27.localConstant c C hC hInv Z hZ s * (‖F a‖+‖U a‖) :=
  P053.E27.localizedValue_bound c C hC hInv Z hZ s (U a) (F a)

end P053.E27CoreLinear

namespace P053.E27CoreLinear
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {ι : Type v} {r : ℕ}
  (chart : ι → A.Chart) (K : ι → Set A.Model)
  (c : ∀ j, NestedCutoffs A (chart j) (K j))
  (C : ι → Fin A.dimension → A.Model → P046.Composition.RealMat r)
  (hC : ∀ j a, ContDiffOn ℝ ∞ (C j a) (A.domain (chart j)))
  (hInv : ∀ j, ∀ x ∈ A.domain (chart j), ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients (C j)) x ξ).det)
  (Z : ι → A.Model → P046.Composition.RealMat r)
  (hZ : ∀ j, ContDiffOn ℝ ∞ (Z j) (A.domain (chart j)))
  {D : Type w} [AddCommGroup D] [Module ℝ D]
  (s : ℤ)
  (U F : D →ₗ[ℝ] P053.E27Family.Charts (A := A) (ι := ι) (r := r) s)
  (hgraph : ∀ a j, P053.E27.OriginalGraph (c j) (C j) (hC j) (Z j) (hZ j)
    s (U a j) (F a j))
  (B : ℝ) (hB : ∀ j, P053.E27.localConstant (c j) (C j) (hC j) (hInv j)
    (Z j) (hZ j) s ≤ B)

def component (j : ι) : D →ₗ[ℝ] Chart A.dimension r s where
  toFun a := U a j
  map_add' a b := congrArg (fun v : P053.E27Family.Charts (A := A) (ι := ι) (r := r) s => v j)
    (U.map_add a b)
  map_smul' t a := congrArg (fun v : P053.E27Family.Charts (A := A) (ι := ι) (r := r) s => v j)
    (U.map_smul t a)

/-- The actual same-value E27 family is linear on the original graph core.
The proof uses distribution faithfulness at each chart's gained order. -/
def family : D →ₗ[ℝ] P053.E27Family.Charts (A := A) (ι := ι) (r := r) (s+1) where
  toFun a := P053.E27Family.family chart K c C hC hInv Z hZ s (U a) (F a) B hB
  map_add' a b := by
    apply Subtype.ext
    funext j
    exact (gain (c j) (C j) (hC j) (hInv j) (Z j) (hZ j) s
      (component s U j) (component s F j) (fun a => hgraph a j)).map_add a b
  map_smul' t a := by
    apply Subtype.ext
    funext j
    exact (gain (c j) (C j) (hC j) (hInv j) (Z j) (hZ j) s
      (component s U j) (component s F j) (fun a => hgraph a j)).map_smul t a

theorem family_distribution (a : D) (j : ι) (g : P046.SignedTests.Test A.dimension r) :
    P046.SignedTests.distribution A.dimension r (s+1)
      (family chart K c C hC hInv Z hZ s U F hgraph B hB a j) g =
      P046.SignedTests.distribution A.dimension r s
        ((c j).inner.signedMultiplier r s (U a j)) g :=
  P053.E27Family.component_distribution chart K c C hC hInv Z hZ s
    (U a) (F a) B hB (hgraph a) j g

theorem family_bound (hB0 : 0 ≤ B) (a : D) :
    ‖family chart K c C hC hInv Z hZ s U F hgraph B hB a‖ ≤ B * (‖F a‖+‖U a‖) :=
  P053.E27Family.family_norm chart K c C hC hInv Z hZ s (U a) (F a) B hB0 hB

end P053.E27CoreLinear
