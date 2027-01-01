import FourierCompletionEnergy
import KnotHolonomy.ContractRevision20261125.P003.P033OriginalPositiveCompactMatrixMultiplier

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option maxHeartbeats 900000
open scoped Topology ENNReal BigOperators ContDiff InnerProductSpace SchwartzMap
open MeasureTheory Filter FourierTransform
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeWeakJetFaithfulness NativeCompactMultipliers
open KnotHolonomy.ContractRevision20261125.P003.P033OriginalPositiveCompactMatrixMultiplier
open P038.FourierCompletionEnergy

namespace P038.FourierCompletedMatrix

-- These are the exact verified finite Leibniz helpers from the pinned P038 delta.
-- The public wrappers below preserve their fully qualified original declarations.
elab "nativeMatrixHelper% " n:ident : term => do
  let original := `KnotHolonomy.ContractRevision20261125.P003.P033OriginalPositiveCompactMatrixMultiplier
  let target := ((Lean.Name.num (`_private ++ original) 0) ++ original) ++ n.getId
  Lean.Meta.mkConstWithFreshMVarLevels target

private abbrev boundExists := nativeMatrixHelper% exists_finite_coefficient_bound
private abbrev coefficientLp := nativeMatrixHelper% matrixLp
private abbrev coefficientLp_ae := nativeMatrixHelper% matrixLp_eval
private abbrev coefficientLp_bound := nativeMatrixHelper% matrixLp_le
private abbrev sumLp_ae := nativeMatrixHelper% sumLp_eval
private abbrev sumLp_bound := nativeMatrixHelper% sumLp_le
private abbrev ordered_continuous := nativeMatrixHelper% ord_cont
private abbrev finiteEnergy_bound := nativeMatrixHelper% energy_of_common_rows

variable {d r t m : ℕ}

def coefficientBound (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) : ℝ :=
  Classical.choose (boundExists A hA P hP hAsupp)

theorem coefficientBound_spec (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) :
    0 ≤ coefficientBound A hA P hP hAsupp ∧
      ∀ (a : JetIndex d m) (x : NativeE d),
        ‖orderedMatrixWord A a.2 x‖ ≤ coefficientBound A hA P hP hAsupp :=
  Classical.choose_spec (boundExists A hA P hP hAsupp)

private theorem product_exists (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (J : WeakJetData d r m) :
    ∃ K : WeakJetData d t m,
      (∀ a : JetIndex d m, (fun x : NativeE d => K.slot a x) =ᵐ[volume]
        originalMatrixWeakProductRow A J a) ∧
      (fun x : NativeE d => K.slot (zeroJetIndex d m) x) =ᵐ[volume]
        (fun x => A x (J.slot (zeroJetIndex d m) x)) := by
  obtain ⟨M,hM,hB,K,hRow,hZero,_,_⟩ :=
    originalCompactMatrixMultiplier_orderedWeakJet d r t m P hP A hA hAsupp J
  exact ⟨K,hRow,hZero⟩

def productJet (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (J : WeakJetData d r m) : WeakJetData d t m :=
  Classical.choose (product_exists A hA P hP hAsupp J)

theorem productJet_rows (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (J : WeakJetData d r m) (a : JetIndex d m) :
    (fun x : NativeE d => (productJet A hA P hP hAsupp J).slot a x) =ᵐ[volume]
      originalMatrixWeakProductRow A J a :=
  (Classical.choose_spec (product_exists A hA P hP hAsupp J)).1 a

theorem productJet_zero (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (J : WeakJetData d r m) :
    (fun x : NativeE d => (productJet A hA P hP hAsupp J).slot (zeroJetIndex d m) x) =ᵐ[volume]
      (fun x => A x (J.slot (zeroJetIndex d m) x)) :=
  (Classical.choose_spec (product_exists A hA P hP hAsupp J)).2

/-- Explicit finite ordered Leibniz budget; one derivative bound is uniform over all inputs. -/
def finiteEnergyConstant (d m : ℕ) (M : ℝ) : ℝ :=
  (Fintype.card (JetIndex d m) : ℝ) * ((originalMatrixSplitCount d m : ℝ) * M)^2

theorem productJet_energy (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (J : WeakJetData d r m) :
    (∑ a : JetIndex d m, ‖(productJet A hA P hP hAsupp J).slot a‖^2) ≤
      finiteEnergyConstant d m (coefficientBound A hA P hP hAsupp) *
        (∑ a : JetIndex d m, ‖J.slot a‖^2) := by
  classical
  let M := coefficientBound A hA P hP hAsupp
  have hM : 0 ≤ M := (coefficientBound_spec A hA P hP hAsupp).1
  have hB : ∀ a : JetIndex d m, ∀ x : NativeE d, ‖orderedMatrixWord A a.2 x‖ ≤ M :=
    (coefficientBound_spec A hA P hP hAsupp).2
  let B (a : JetIndex d m) : NativeE d → (NativeE r →L[ℝ] NativeE t) := orderedMatrixWord A a.2
  have hBc (a : JetIndex d m) : Continuous (B a) :=
    ordered_continuous A hA (Nat.le_of_lt_succ a.1.isLt) a.2
  let L (a : JetIndex d m) : ChartL2 d r →L[ℝ] ChartL2 d t :=
    coefficientLp (B a) (hBc a) M hM (hB a)
  let I (a : JetIndex d m) := originalOrderedMatrixSplits a.1.val a.2
  let V (a : JetIndex d m) : ChartL2 d t :=
    ((I a).map (fun s => L (originalMatrixLeftSlot a s) (J.slot (originalMatrixRightSlot a s)))).sum
  have hV (a : JetIndex d m) :
      (fun x : NativeE d => V a x) =ᵐ[volume] originalMatrixWeakProductRow A J a := by
    apply sumLp_ae (I a)
    intro s
    exact coefficientLp_ae (B (originalMatrixLeftSlot a s))
      (hBc (originalMatrixLeftSlot a s)) M hM (hB (originalMatrixLeftSlot a s)) _
  have hslotEq (a : JetIndex d m) : (productJet A hA P hP hAsupp J).slot a = V a :=
    Lp.ext ((productJet_rows A hA P hP hAsupp J a).trans (hV a).symm)
  simp_rw [hslotEq]
  let S : ℝ := ∑ b : JetIndex d m, ‖J.slot b‖^2
  have hslot (b : JetIndex d m) : ‖J.slot b‖ ≤ Real.sqrt S := by
    have hb : ‖J.slot b‖^2 ≤ S :=
      Finset.single_le_sum (fun a _ => sq_nonneg ‖J.slot a‖) (Finset.mem_univ b)
    calc
      ‖J.slot b‖ = Real.sqrt (‖J.slot b‖^2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ _ := Real.sqrt_le_sqrt hb
  have hRow (a : JetIndex d m) : ‖V a‖ ≤ ((I a).length : ℝ) * (M * Real.sqrt S) := by
    apply sumLp_bound (I a)
    intro s
    have hterm := coefficientLp_bound (B (originalMatrixLeftSlot a s))
      (hBc (originalMatrixLeftSlot a s)) M hM (hB (originalMatrixLeftSlot a s))
      (J.slot (originalMatrixRightSlot a s))
    exact hterm.trans (mul_le_mul_of_nonneg_left (hslot (originalMatrixRightSlot a s)) hM)
  exact finiteEnergy_bound J V M hM hRow

/-- Product in the same original completion, determined by the original weak derivative distribution. -/
def productCompletion (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (u : SchwartzGraphCompletion d r m) : SchwartzGraphCompletion d t m :=
  weakJetToGraphCompletion d t m (productJet A hA P hP hAsupp (completedWeakJet d r m u))

@[simp] theorem productCompletion_weakJet (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (u : SchwartzGraphCompletion d r m) :
    completedWeakJet d t m (productCompletion A hA P hP hAsupp u) =
      productJet A hA P hP hAsupp (completedWeakJet d r m u) :=
  completedWeakJet_inverse d t m _

theorem productCompletion_zero_ae (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (u : SchwartzGraphCompletion d r m) :
    (fun x : NativeE d => completedWeakSlot d t m (zeroJetIndex d m)
      (productCompletion A hA P hP hAsupp u) x) =ᵐ[volume]
        (fun x => A x (completedWeakSlot d r m (zeroJetIndex d m) u x)) := by
  change (fun x : NativeE d => (completedWeakJet d t m (productCompletion A hA P hP hAsupp u)).slot
    (zeroJetIndex d m) x) =ᵐ[volume] _
  rw [productCompletion_weakJet]
  exact productJet_zero A hA P hP hAsupp _

def completedMatrixConstant (d m : ℕ) (M : ℝ) : ℝ :=
  Real.sqrt (finiteEnergyConstant d m M * (m+1 : ℕ))

theorem productCompletion_bound (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (u : SchwartzGraphCompletion d r m) :
    ‖productCompletion A hA P hP hAsupp u‖ ≤
      completedMatrixConstant d m (coefficientBound A hA P hP hAsupp) * ‖u‖ := by
  have hIn := (completedWeakJet_energy_bounds d r m u).2
  have hOut := (completedWeakJet_energy_bounds d t m (productCompletion A hA P hP hAsupp u)).1
  rw [productCompletion_weakJet] at hOut
  have hEnergy := productJet_energy A hA P hP hAsupp (completedWeakJet d r m u)
  have hC : 0 ≤ finiteEnergyConstant d m (coefficientBound A hA P hP hAsupp) := by
    unfold finiteEnergyConstant; positivity
  have hSq : ‖productCompletion A hA P hP hAsupp u‖^2 ≤
      (finiteEnergyConstant d m (coefficientBound A hA P hP hAsupp) * (m+1 : ℕ)) * ‖u‖^2 := by
    exact (hOut.trans hEnergy).trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hIn hC)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).1
  have hCm : 0 ≤ finiteEnergyConstant d m (coefficientBound A hA P hP hAsupp) * (m+1 : ℕ) :=
    mul_nonneg hC (Nat.cast_nonneg _)
  change _ ≤ (Real.sqrt (finiteEnergyConstant d m (coefficientBound A hA P hP hAsupp) * (m+1 : ℕ)) * ‖u‖)^2
  rw [mul_pow,Real.sq_sqrt hCm]
  exact hSq


theorem productCompletion_add (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (u v : SchwartzGraphCompletion d r m) :
    productCompletion A hA P hP hAsupp (u+v) =
      productCompletion A hA P hP hAsupp u + productCompletion A hA P hP hAsupp v := by
  apply completedWeakH0_injective d t m
  rw [map_add]
  apply Lp.ext
  have huv := productCompletion_zero_ae A hA P hP hAsupp (u+v)
  simp only [map_add] at huv
  filter_upwards [huv,productCompletion_zero_ae A hA P hP hAsupp u,
    productCompletion_zero_ae A hA P hP hAsupp v,
    Lp.coeFn_add (completedWeakSlot d r m (zeroJetIndex d m) u)
      (completedWeakSlot d r m (zeroJetIndex d m) v),
    Lp.coeFn_add (completedWeakSlot d t m (zeroJetIndex d m) (productCompletion A hA P hP hAsupp u))
      (completedWeakSlot d t m (zeroJetIndex d m) (productCompletion A hA P hP hAsupp v))]
      with x hProd hu hv hi ho
  rw [hProd,ho]
  change A x (((completedWeakSlot d r m (zeroJetIndex d m)) u +
    (completedWeakSlot d r m (zeroJetIndex d m)) v) x) = _
  rw [hi]
  change A x ((completedWeakSlot d r m (zeroJetIndex d m)) u x +
    (completedWeakSlot d r m (zeroJetIndex d m)) v x) =
      (completedWeakSlot d t m (zeroJetIndex d m)) (productCompletion A hA P hP hAsupp u) x +
      (completedWeakSlot d t m (zeroJetIndex d m)) (productCompletion A hA P hP hAsupp v) x
  rw [map_add,hu,hv]

theorem productCompletion_smul (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (c : ℝ) (u : SchwartzGraphCompletion d r m) :
    productCompletion A hA P hP hAsupp (c • u) = c • productCompletion A hA P hP hAsupp u := by
  apply completedWeakH0_injective d t m
  rw [map_smul]
  apply Lp.ext
  have hcu := productCompletion_zero_ae A hA P hP hAsupp (c • u)
  simp only [map_smul] at hcu
  filter_upwards [hcu,productCompletion_zero_ae A hA P hP hAsupp u,
    Lp.coeFn_smul c (completedWeakSlot d r m (zeroJetIndex d m) u),
    Lp.coeFn_smul c (completedWeakSlot d t m (zeroJetIndex d m) (productCompletion A hA P hP hAsupp u))]
      with x hProd hu hi ho
  rw [hProd,ho]
  change A x ((c • completedWeakSlot d r m (zeroJetIndex d m) u) x) = _
  rw [hi]
  change A x (c • completedWeakSlot d r m (zeroJetIndex d m) u x) =
    c • completedWeakSlot d t m (zeroJetIndex d m) (productCompletion A hA P hP hAsupp u) x
  rw [map_smul,hu]

def productLinear (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) : SchwartzGraphCompletion d r m →ₗ[ℝ] SchwartzGraphCompletion d t m where
  toFun := productCompletion A hA P hP hAsupp
  map_add' := productCompletion_add A hA P hP hAsupp
  map_smul' := productCompletion_smul A hA P hP hAsupp

/-- E12 on the literal original completed positive chart spaces, at every finite order. -/
def completedCompactMatrix (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) : SchwartzGraphCompletion d r m →L[ℝ] SchwartzGraphCompletion d t m :=
  (productLinear A hA P hP hAsupp).mkContinuous
    (completedMatrixConstant d m (coefficientBound A hA P hP hAsupp))
    (productCompletion_bound A hA P hP hAsupp)

theorem completedCompactMatrix_norm (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) :
    ‖completedCompactMatrix A hA P hP hAsupp‖ ≤
      completedMatrixConstant d m (coefficientBound A hA P hP hAsupp) := by
  apply (completedCompactMatrix A hA P hP hAsupp).opNorm_le_bound (Real.sqrt_nonneg _)
  exact productCompletion_bound A hA P hP hAsupp

/-- Exact finite subset-multiplicity Leibniz rows, retained after completion. -/
theorem completedCompactMatrix_rows (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (u : SchwartzGraphCompletion d r m) (a : JetIndex d m) :
    (fun x : NativeE d => completedWeakSlot d t m a (completedCompactMatrix A hA P hP hAsupp u) x) =ᵐ[volume]
      originalMatrixWeakProductRow A (completedWeakJet d r m u) a := by
  change (fun x : NativeE d => (completedWeakJet d t m (productCompletion A hA P hP hAsupp u)).slot a x)
    =ᵐ[volume] _
  rw [productCompletion_weakJet]
  exact productJet_rows A hA P hP hAsupp _ a

theorem completedCompactMatrix_zero_ae (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (u : SchwartzGraphCompletion d r m) :
    (fun x : NativeE d => completedWeakSlot d t m (zeroJetIndex d m)
      (completedCompactMatrix A hA P hP hAsupp u) x) =ᵐ[volume]
        (fun x => A x (completedWeakSlot d r m (zeroJetIndex d m) u x)) :=
  productCompletion_zero_ae A hA P hP hAsupp u


private abbrev ordered_leibniz := nativeMatrixHelper% smooth_ordered_leibniz

theorem completedCompactMatrix_core_ae (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (f : SchwartzGraphCore d r m) (a : JetIndex d m) :
    (fun x : NativeE d => completedWeakSlot d t m a
      (completedCompactMatrix A hA P hP hAsupp (f : SchwartzGraphCompletion d r m)) x) =ᵐ[volume]
        orderedMatrixWord (fun x => A x (schwartzReadout d r m f x)) a.2 := by
  have hRows := completedCompactMatrix_rows A hA P hP hAsupp (f : SchwartzGraphCompletion d r m) a
  rw [completedWeakJet_core] at hRows
  have hslot (b : JetIndex d m) :
      (fun x : NativeE d => (graphCoreWeakJet d r m f).slot b x) =ᵐ[volume]
        orderedMatrixWord (fun x => schwartzReadout d r m f x) b.2 := by
    apply ((weakSchwartzSlot d r b.1.val b.2 (schwartzReadout d r m f)).coeFn_toLp 2 volume).trans
    exact Eventually.of_forall (fun x => weakSchwartzSlot_tensor_readback d r b.1.val b.2 _ x)
  filter_upwards [hRows,ae_all_iff.2 hslot] with x hR hS
  rw [hR,ordered_leibniz A (fun x => schwartzReadout d r m f x) hA
    ((schwartzReadout d r m f).smooth (m : ℕ∞)) (Nat.le_of_lt_succ a.1.isLt) a.2]
  change ((originalOrderedMatrixSplits a.1.val a.2).map
    (fun s => (orderedMatrixWord A s.left x) ((graphCoreWeakJet d r m f).slot (originalMatrixRightSlot a s) x))).sum =
    ((originalOrderedMatrixSplits a.1.val a.2).map
    (fun s => (orderedMatrixWord A s.left x) (orderedMatrixWord (fun y => schwartzReadout d r m f y) s.right x))).sum
  congr 1
  apply List.map_congr_left
  intro s hs
  rw [hS (originalMatrixRightSlot a s)]
  rfl

/-- The new completed product has exactly the old verified E12 tensor readout. -/
theorem completedCompactMatrix_original_core (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (f : SchwartzGraphCore d r m) :
    completedGraphJets d t m (completedCompactMatrix A hA P hP hAsupp (f : SchwartzGraphCompletion d r m)) =
      completedMatrixCLM d r t m P hP A hAsupp hA (f : SchwartzGraphCompletion d r m) := by
  funext n
  apply tensorWeakBlocks_separate_L2 d t n.val
  intro a
  change completedWeakSlot d t m ⟨n,a⟩ (completedCompactMatrix A hA P hP hAsupp ↑f) = _
  apply Lp.ext
  filter_upwards [completedCompactMatrix_core_ae A hA P hP hAsupp f ⟨n,a⟩,
    completedMatrixCLM_core_ae d r t m P hP A hAsupp hA f n,
    (tensorWeakBlockCLM d t n.val a).coeFn_compLpL
      (completedMatrixCLM d r t m P hP A hAsupp hA (f : SchwartzGraphCompletion d r m) n)]
      with x hNew hOld hBlock
  rw [hNew,hBlock,hOld]
  change orderedMatrixWord (fun y => A y (schwartzReadout d r m f y)) a x =
    tensorWeakBlockCLM d t n.val a (tensorCoefficientCLM d t n.val
      (iteratedFDeriv ℝ n.val (fun y => A y (schwartzReadout d r m f y)) x))
  exact (tensorWeakBlock_coefficients d t n.val a _).symm

/-- Original E12 bounded tensor operator factors through the same original weak-jet completion. -/
theorem completedCompactMatrix_original (A : NativeE d → (NativeE r →L[ℝ] NativeE t))
    (hA : ContDiff ℝ (m : ℕ∞) A) (P : Set (NativeE d)) (hP : IsCompact P)
    (hAsupp : tsupport A ⊆ P) (u : SchwartzGraphCompletion d r m) :
    completedGraphJets d t m (completedCompactMatrix A hA P hP hAsupp u) =
      completedMatrixCLM d r t m P hP A hAsupp hA u := by
  let p : SchwartzGraphCompletion d r m → Prop := fun v =>
    completedGraphJets d t m (completedCompactMatrix A hA P hP hAsupp v) =
      completedMatrixCLM d r t m P hP A hAsupp hA v
  change p u
  apply DenseRange.induction_on (p := p) (schwartzGraphCompletion_dense d r m) u
  · exact isClosed_eq
      ((completedGraphJets d t m).continuous.comp (completedCompactMatrix A hA P hP hAsupp).continuous)
      (completedMatrixCLM d r t m P hP A hAsupp hA).continuous
  · exact completedCompactMatrix_original_core A hA P hP hAsupp

end P038.FourierCompletedMatrix
