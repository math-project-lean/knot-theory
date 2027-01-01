import P053E27Uniform

/-! A common fixed-profile budget for the unchanged E27 representatives.
Chosen bounds inside individual finite-symbol objects are never assumed
uniform. Their actual values identify them with translated profile objects,
whose carrier volume and finite-jet bounds are proved unchanged. -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option warningAsError false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
open Set Function MeasureTheory
open scoped Topology ContDiff BigOperators Matrix.Norms.Elementwise
open KnotHolonomy.ContractRevision20261117.SourceForward0306
open NativeEuclideanL2 NativeFiniteFourier NativeCompactMultipliers NativeWeakJetFaithfulness
open P038.Cutoffs P038.SignedFourier P038.WeakFirstOrderCommutator
open P038.FourierCompletedMatrix P038.NegativeMatrixMultiplier P038.MatrixUniformBounds
open P046 P046.SymbolOperator P046.SymbolTranslation





namespace P053.E27Uniform
universe u v
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {i : A.Chart} {K : Set A.Model}

def scalarCompact (c : NativeCutoff A i K) (r : ℕ) : CompactMatrix A.dimension r r where
  value := c.scalarMatrix r
  smooth := c.scalarMatrix_smooth r
  carrier := c.carrier
  compact := c.compact_carrier
  support := c.scalarMatrix_support r

theorem cutoff_scalar_exact (c : NativeCutoff A i K) (r : ℕ) (s : ℤ) :
    c.signedMultiplier r s = P053.E26.matrixMultiplier (scalarCompact c r) s := by
  ext u : 1
  apply P046.SignedTests.distribution_injective
  ext g : 1
  rw [P053.E26.cutoff_distribution,P053.E26.matrixMultiplier_distribution]
  congr 1
  apply SchwartzMap.ext
  intro z
  change c.value z • g z =
    ContinuousLinearMap.adjoint (c.value z • ContinuousLinearMap.id ℝ (NativeE r)) (g z)
  simp only [map_smul,ContinuousLinearMap.adjoint_id,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.id_apply]

theorem matrixBudget_nonnegative {d r t : ℕ} (L : CompactMatrix d r t) (s : ℤ) :
    0 ≤ P053.E26.matrixBudget L s :=
  P038.SignedMatrixMultiplier.budget_nonneg s L.value (L.smooth.of_le (by simp))
    L.carrier L.compact L.support

variable {ι : Type v} {κ : Type*} [Fintype κ] {r : ℕ}
  (chart : ι → A.Chart) (K : ι → Set A.Model)
  (c : ∀ j, NestedCutoffs A (chart j) (K j))
  (C : ι → Fin A.dimension → A.Model → Composition.RealMat r)
  (hC : ∀ j a, ContDiffOn ℝ ∞ (C j a) (A.domain (chart j)))
  (hInv : ∀ j, ∀ x ∈ A.domain (chart j), ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (I07FourierCore.p1dag (I07FourierCore.complexifyCoefficients (C j)) x ξ).det)
  (Z : ι → A.Model → Composition.RealMat r)
  (hZ : ∀ j, ContDiffOn ℝ ∞ (Z j) (A.domain (chart j)))

/-- Only literal fixed-profile value identities are fields. The uniform
operator bound and the E27 gain are proved below from the stored finite
profile jets. No desired elliptic or per-chart chosen-constant bound occurs. -/
structure Profiles (s : ℤ) where
  index : ι → κ
  shift : ι → A.Model
  q : κ → FiniteSymbol A.dimension r r s
  b : κ → FiniteSymbol A.dimension r r s
  innerMatrix : κ → CompactMatrix A.dimension r r
  middleMatrix : κ → CompactMatrix A.dimension r r
  commutatorMatrix : κ → CompactMatrix A.dimension r r
  q_value : ∀ j, (CutoffWeak.qObject (c j) (C j) (hC j) (hInv j) s).value =
    (finiteTranslated (q (index j)) (shift j)).value
  b_value : ∀ j, (CutoffWeak.bObject (c j) (C j) (hC j) (hInv j) (Z j) (hZ j) s).value =
    (finiteTranslated (b (index j)) (shift j)).value
  inner_value : ∀ j, (c j).inner.scalarMatrix r = fun z => (innerMatrix (index j)).value (z-shift j)
  middle_value : ∀ j, (c j).middle.scalarMatrix r = fun z => (middleMatrix (index j)).value (z-shift j)
  commutator_value : ∀ j,
    (commutatorTranspose (P053.E27.compactLeading (c j) (C j) (hC j)) (c j).inner).adjoint.value =
      fun z => (commutatorMatrix (index j)).value (z-shift j)

variable (s : ℤ) (P : Profiles (κ := κ) chart K c C hC hInv Z hZ s)

def profileConstant (a : κ) : ℝ :=
  commonConstant (A := A) s (P.q a) (P.b a)
    (P053.E26.matrixBudget (P.innerMatrix a) s)
    (P053.E26.matrixBudget (P.middleMatrix a) s)
    (P053.E26.matrixBudget (P.commutatorMatrix a) s)

def uniformConstant : ℝ := ∑ a, profileConstant chart K c C hC hInv Z hZ s P a

theorem uniformConstant_nonnegative : 0 ≤ uniformConstant chart K c C hC hInv Z hZ s P :=
  Finset.sum_nonneg (fun a _ => commonConstant_nonneg s (P.q a) (P.b a) _ _ _)

theorem profileConstant_le (a : κ) :
    profileConstant chart K c C hC hInv Z hZ s P a ≤
      uniformConstant chart K c C hC hInv Z hZ s P := by
  classical
  unfold uniformConstant profileConstant
  exact Finset.single_le_sum (fun b _ => commonConstant_nonneg s (P.q b) (P.b b)
    (P053.E26.matrixBudget (P.innerMatrix b) s)
    (P053.E26.matrixBudget (P.middleMatrix b) s)
    (P053.E26.matrixBudget (P.commutatorMatrix b) s))
    (Finset.mem_univ a)

theorem actual_value_uniform (j : ι) (u Pu : Chart A.dimension r s) :
    ‖P053.E27.localizedValue (c j) (C j) (hC j) (hInv j) (Z j) (hZ j) s u Pu‖ ≤
      uniformConstant chart K c C hC hInv Z hZ s P * (‖Pu‖+‖u‖) := by
  have hinner (v : Chart A.dimension r s) :
      ‖(c j).inner.signedMultiplier r s v‖ ≤
        P053.E26.matrixBudget (P.innerMatrix (P.index j)) s * ‖v‖ := by
    rw [cutoff_scalar_exact]
    exact matrix_translated_bound _ (P.innerMatrix (P.index j)) (P.shift j) (P.inner_value j) s v
  have hmiddle (v : Chart A.dimension r s) :
      ‖(c j).middle.signedMultiplier r s v‖ ≤
        P053.E26.matrixBudget (P.middleMatrix (P.index j)) s * ‖v‖ := by
    rw [cutoff_scalar_exact]
    exact matrix_translated_bound _ (P.middleMatrix (P.index j)) (P.shift j) (P.middle_value j) s v
  have hcomm (v : Chart A.dimension r s) :
      ‖P053.E26.commutatorValue (P053.E27.compactLeading (c j) (C j) (hC j))
        (c j).inner s v‖ ≤ P053.E26.matrixBudget (P.commutatorMatrix (P.index j)) s * ‖v‖ := by
    exact matrix_translated_bound _ (P.commutatorMatrix (P.index j)) (P.shift j)
      (P.commutator_value j) s v
  exact (localizedValue_common_bound (c j) (C j) (hC j) (hInv j) (Z j) (hZ j) s
    (P.q (P.index j)) (P.b (P.index j)) (P.shift j) (P.q_value j) (P.b_value j)
    (P053.E26.matrixBudget (P.innerMatrix (P.index j)) s)
    (P053.E26.matrixBudget (P.middleMatrix (P.index j)) s)
    (P053.E26.matrixBudget (P.commutatorMatrix (P.index j)) s)
    (matrixBudget_nonnegative _ s) (matrixBudget_nonnegative _ s) (matrixBudget_nonnegative _ s)
    hinner hmiddle hcomm u Pu).trans
      (mul_le_mul_of_nonneg_right (profileConstant_le chart K c C hC hInv Z hZ s P _)
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))

local notation "Charts" z => P053.E27Family.Charts (A := A) (ι := ι) (r := r) z

def family (u Pu : Charts s) : Charts (s+1) :=
  P053.HilbertAssembly.family Pu u
    (P053.E27Family.values chart K c C hC hInv Z hZ s u Pu)
    (uniformConstant chart K c C hC hInv Z hZ s P)
    (fun j => actual_value_uniform chart K c C hC hInv Z hZ s P j (u j) (Pu j))

theorem family_same_value (u Pu : Charts s) (j : ι) :
    family chart K c C hC hInv Z hZ s P u Pu j =
      P053.E27.localizedValue (c j) (C j) (hC j) (hInv j) (Z j) (hZ j) s (u j) (Pu j) := rfl

theorem family_distribution (u Pu : Charts s)
    (hgraph : ∀ j, P053.E27.OriginalGraph (c j) (C j) (hC j) (Z j) (hZ j) s (u j) (Pu j))
    (j : ι) (g : P046.SignedTests.Test A.dimension r) :
    P046.SignedTests.distribution A.dimension r (s+1)
      (family chart K c C hC hInv Z hZ s P u Pu j) g =
        P046.SignedTests.distribution A.dimension r s ((c j).inner.signedMultiplier r s (u j)) g :=
  P053.E27.localizedValue_distribution (c j) (C j) (hC j) (hInv j) (Z j) (hZ j) s
    (u j) (Pu j) (hgraph j) g

theorem family_bound (u Pu : Charts s) :
    ‖family chart K c C hC hInv Z hZ s P u Pu‖ ≤
      uniformConstant chart K c C hC hInv Z hZ s P * (‖Pu‖+‖u‖) :=
  P053.HilbertAssembly.family_norm Pu u _ _
    (uniformConstant_nonnegative chart K c C hC hInv Z hZ s P) _

section PhysicalReceiving
open NativeSobolevCompletion
universe w
variable {D T : Type w} [AddCommGroup D] [Module ℝ D] [AddCommGroup T] [Module ℝ T]
  (FS : ℕ → PreInnerProductSpace.Core ℝ D)
  (FT : ℕ → PreInnerProductSpace.Core ℝ T)
  (down : ∀ m, completedCore (FS m) →L[ℝ] completedCore (FS 0))
  (G : P053.G04.ReceivingData chart K c FS FT down s)

/-- G04 receives the actual unchanged E27 family with a genuinely common
finite-profile constant, even for the original infinite product-end atlas. -/
theorem actual_receiving_call
    (u : P053.PhysicalSigned.Carrier FS s) (Pu : P053.PhysicalSigned.Carrier FT s)
    (hgraph : ∀ j, P053.E27.OriginalGraph (c j) (C j) (hC j) (Z j) (hZ j) s
      (G.sourceOuter u j) (G.targetOuter Pu j)) :
    ∃ v : P053.PhysicalSigned.Carrier FS (s+1),
      v = G.reconstructNext (family chart K c C hC hInv Z hZ s P
        (G.sourceOuter u) (G.targetOuter Pu)) ∧
      (∀ φ : D, P053.PhysicalSigned.distribution FS down (s+1) v φ =
        P053.PhysicalSigned.distribution FS down s u φ) ∧
      ‖v‖ ≤ (Real.sqrt 2 * G.Aout * uniformConstant chart K c C hC hInv Z hZ s P * G.Btilde) *
        (‖Pu‖+‖u‖) := by
  refine ⟨G.reconstructNext (family chart K c C hC hInv Z hZ s P
    (G.sourceOuter u) (G.targetOuter Pu)),rfl,?_,?_⟩
  · intro φ
    rw [G.reconstructNext_distribution,← P053.G04.original_partition_distribution
      chart K c FS FT down s G u φ]
    apply tsum_congr
    intro j
    exact family_distribution chart K c C hC hInv Z hZ s P _ _ hgraph j (G.tests φ j)
  · exact P053.HilbertAssembly.reconstruct_bound G.reconstructNext G.Aout
      (uniformConstant chart K c C hC hInv Z hZ s P) G.Btilde G.Aout_nonneg
      (uniformConstant_nonnegative chart K c C hC hInv Z hZ s P) G.Btilde_nonneg
      G.reconstructNext_bound u Pu (G.targetOuter Pu) (G.sourceOuter u) _
      (fun j => actual_value_uniform chart K c C hC hInv Z hZ s P j
        (G.sourceOuter u j) (G.targetOuter Pu j)) (G.targetOuter_bound Pu) (G.sourceOuter_bound u)

end PhysicalReceiving
end P053.E27Uniform

namespace P053.E27Uniform
open I07FourierCore

/-- Original coefficients need only agree on the unchanged chart domain.
The actual compact cutoff makes their q symbols globally identical. -/
theorem q_eq_of_original_domain {d r : ℕ} (U : Set (Point d))
    (C D : Fin d → Point d → Mat r) (χ ρ : Point d → ℝ)
    (hχ : tsupport χ ⊆ U) (hC : ∀ j, EqOn (C j) (D j) U) :
    q C χ ρ = q D χ ρ := by
  funext x ξ
  by_cases hx : x ∈ U
  · simp only [q,inversePrincipal,p1dag,fun j => hC j hx]
  · have hz : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχ h))
    rw [q_of_spatial_cutoff_zero C χ ρ x ξ hz,q_of_spatial_cutoff_zero D χ ρ x ξ hz]

/-- The derivative term of the original remainder is preserved as well:
differentiate the proved global q equality, retaining every zero-order term. -/
theorem b_eq_of_original_domain {d r : ℕ} (U : Set (Point d))
    (C D : Fin d → Point d → Mat r) (C0 D0 : Point d → Mat r)
    (χ ρ : Point d → ℝ) (hχ : tsupport χ ⊆ U)
    (hC : ∀ j, EqOn (C j) (D j) U) (h0 : EqOn C0 D0 U) :
    b C C0 χ ρ = b D D0 χ ρ := by
  have hq := q_eq_of_original_domain U C D χ ρ hχ hC
  funext x ξ
  by_cases hx : x ∈ U
  · simp only [b,hq,spatialPartial,fun j => hC j hx,h0 hx]
  · have hleft : b C C0 χ ρ x ξ = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun z => b C C0 χ ρ z ξ)
      (fun h => hx (hχ (P046.CutoffGeometry.b_support C C0 χ ρ ξ h)))
    have hright : b D D0 χ ρ x ξ = 0 := image_eq_zero_of_notMem_tsupport
      (f := fun z => b D D0 χ ρ z ξ)
      (fun h => hx (hχ (P046.CutoffGeometry.b_support D D0 χ ρ ξ h)))
    exact hleft.trans hright.symm

/-- The same original outer-cutoff extension is independent of field
values outside the original domain. This fixes the commutator profile too. -/
theorem extension_eq_of_original_domain {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (U : Set X) (χ : X → ℝ) (v w : X → Y) (hvw : EqOn v w U) :
    coefficientExtension U χ v = coefficientExtension U χ w := by
  funext x
  by_cases hx : x ∈ U
  · rw [coefficientExtension_on χ v x hx,coefficientExtension_on χ w x hx,hvw hx]
  · simp only [coefficientExtension,Set.indicator_of_notMem hx]

end P053.E27Uniform

namespace P053.E27Uniform
open I07FourierCore P046.LocalTranspose
universe u v w
variable {M : Type u} [TopologicalSpace M] [T2Space M]
  {A : NativeAtlasData M} {ι : Type v} {κ : Type w} [Fintype κ] {r : ℕ}
  (chart : ι → A.Chart) (K : ι → Set A.Model)
  (c : ∀ j, NestedCutoffs A (chart j) (K j))
  (C : ι → Fin A.dimension → A.Model → Composition.RealMat r)
  (hC : ∀ j a, ContDiffOn ℝ ∞ (C j a) (A.domain (chart j)))
  (hInv : ∀ j, ∀ x ∈ A.domain (chart j), ∀ ξ : A.Model, ξ ≠ 0 →
    IsUnit (p1dag (complexifyCoefficients (C j)) x ξ).det)
  (Z : ι → A.Model → Composition.RealMat r)
  (hZ : ∀ j, ContDiffOn ℝ ∞ (Z j) (A.domain (chart j)))

/-- A product rechart keeps the same coordinate variable. Its exact
q/b objects and all multiplier profiles therefore have translation zero.
Only domain, cutoff and actual coefficient identities are required. -/
def stationaryProfiles (index : ι → κ) (reference : κ → ι)
    (hdomain : ∀ j, A.domain (chart j) = A.domain (chart (reference (index j))))
    (hinner : ∀ j, (c j).inner.value = (c (reference (index j))).inner.value)
    (hmiddle : ∀ j, (c j).middle.value = (c (reference (index j))).middle.value)
    (houter : ∀ j, (c j).outer.value = (c (reference (index j))).outer.value)
    (hleading : ∀ j a, EqOn (C j a) (C (reference (index j)) a) (A.domain (chart j)))
    (hzero : ∀ j, EqOn (Z j) (Z (reference (index j))) (A.domain (chart j)))
    (s : ℤ) : Profiles (κ := κ) chart K c C hC hInv Z hZ s where
  index := index
  shift := fun _ => 0
  q a := CutoffWeak.qObject (c (reference a)) (C (reference a))
    (hC (reference a)) (hInv (reference a)) s
  b a := CutoffWeak.bObject (c (reference a)) (C (reference a))
    (hC (reference a)) (hInv (reference a)) (Z (reference a)) (hZ (reference a)) s
  innerMatrix a := scalarCompact (c (reference a)).inner r
  middleMatrix a := scalarCompact (c (reference a)).middle r
  commutatorMatrix a :=
    (commutatorTranspose (P053.E27.compactLeading (c (reference a))
      (C (reference a)) (hC (reference a))) (c (reference a)).inner).adjoint
  q_value := by
    intro j
    have hq := q_eq_of_original_domain (A.domain (chart j))
      (complexifyCoefficients (C j)) (complexifyCoefficients (C (reference (index j))))
      (c j).middle.value (P046.CutoffGeometry.highFrequency A.dimension)
      ((c j).middle.support_subset.trans (c j).middle.carrier_subset)
      (fun a z hz => by
        change complexifyMatrix (C j a z) = complexifyMatrix (C (reference (index j)) a z)
        rw [hleading j a hz])
    funext z ξ
    change Composition.action r (q (complexifyCoefficients (C j)) (c j).middle.value
      (P046.CutoffGeometry.highFrequency A.dimension) z ξ) =
      Composition.action r (q (complexifyCoefficients (C (reference (index j))))
        (c (reference (index j))).middle.value
        (P046.CutoffGeometry.highFrequency A.dimension) (z-0) ξ)
    rw [sub_zero,← hmiddle j]
    exact congrArg (Composition.action r) (congrFun (congrFun hq z) ξ)
  b_value := by
    intro j
    have hb := b_eq_of_original_domain (A.domain (chart j))
      (complexifyCoefficients (C j)) (complexifyCoefficients (C (reference (index j))))
      (fun z => complexifyMatrix (Z j z)) (fun z => complexifyMatrix (Z (reference (index j)) z))
      (c j).middle.value (P046.CutoffGeometry.highFrequency A.dimension)
      ((c j).middle.support_subset.trans (c j).middle.carrier_subset)
      (fun a z hz => by
        change complexifyMatrix (C j a z) = complexifyMatrix (C (reference (index j)) a z)
        rw [hleading j a hz])
      (fun z hz => congrArg complexifyMatrix (hzero j hz))
    funext z ξ
    change Composition.action r (b (complexifyCoefficients (C j))
      (fun y => complexifyMatrix (Z j y)) (c j).middle.value
      (P046.CutoffGeometry.highFrequency A.dimension) z ξ) =
      Composition.action r (b (complexifyCoefficients (C (reference (index j))))
        (fun y => complexifyMatrix (Z (reference (index j)) y))
        (c (reference (index j))).middle.value
        (P046.CutoffGeometry.highFrequency A.dimension) (z-0) ξ)
    rw [sub_zero,← hmiddle j]
    exact congrArg (Composition.action r) (congrFun (congrFun hb z) ξ)
  inner_value := by
    intro j
    funext z
    change (c j).inner.value z • ContinuousLinearMap.id ℝ (NativeE r) =
      (c (reference (index j))).inner.value (z-0) • ContinuousLinearMap.id ℝ (NativeE r)
    rw [sub_zero,hinner j]
  middle_value := by
    intro j
    funext z
    change (c j).middle.value z • ContinuousLinearMap.id ℝ (NativeE r) =
      (c (reference (index j))).middle.value (z-0) • ContinuousLinearMap.id ℝ (NativeE r)
    rw [sub_zero,hmiddle j]
  commutator_value := by
    intro j
    have hc : ∀ a, (P053.E27.compactLeading (c j) (C j) (hC j) a).value =
        (P053.E27.compactLeading (c (reference (index j)))
          (C (reference (index j))) (hC (reference (index j))) a).value := by
      intro a
      change coefficientExtension (A.domain (chart j)) (c j).outer.value
        (fun z => realMatrixAction r (C j a z)) =
          coefficientExtension (A.domain (chart (reference (index j))))
            (c (reference (index j))).outer.value
            (fun z => realMatrixAction r (C (reference (index j)) a z))
      rw [houter j,← hdomain j]
      exact extension_eq_of_original_domain _ _ _ _
        (fun z hz => congrArg (realMatrixAction r) (hleading j a hz))
    funext z
    change ContinuousLinearMap.adjoint (-(∑ a : Fin A.dimension,
      (fderiv ℝ (c j).inner.value z (EuclideanSpace.basisFun (Fin A.dimension) ℝ a)) •
        (P053.E27.compactLeading (c j) (C j) (hC j) a).value z)) =
      ContinuousLinearMap.adjoint (-(∑ a : Fin A.dimension,
        (fderiv ℝ (c (reference (index j))).inner.value (z-0)
          (EuclideanSpace.basisFun (Fin A.dimension) ℝ a)) •
          (P053.E27.compactLeading (c (reference (index j)))
            (C (reference (index j))) (hC (reference (index j))) a).value (z-0)))
    simp only [sub_zero,hinner j,hc]

end P053.E27Uniform
