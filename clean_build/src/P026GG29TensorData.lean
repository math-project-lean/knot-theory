import P026GG29TensorPackage
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.GG29Construction
universe u v
variable {M : Type u} [TopologicalSpace M] (A : NativeAtlasData M)
  (L : NativeAtlasLaws A) (F : A.Chart → Type v)
  [∀ i, NormedAddCommGroup (F i)] [∀ i, InnerProductSpace ℝ (F i)]
  (B : NativeAdjointData A F)

/-- Calibrated finite tensor data. The all-degree construction includes the
required degrees 0, 1, and 2, with no extra tensor or coefficient suppliers. -/
structure TensorData where
  ordered : ∀ r : ℕ, NativeOrderedTensorData A F B r
  alternating : ∀ r : ℕ, NativeAlternatingTensorData A F B r
  ordered_prescribed : ∀ r, ordered r = orderedData A F B r
  alternating_prescribed : ∀ r, alternating r = alternatingData A F B r
  ordered_laws : ∀ r, TransportLaws A L (fun i => NativeOrdered A.dimension r (F i))
    (ordered r).toNativeLinearTransport
  alternating_laws : ∀ r, TransportLaws A L (fun i => NativeAlternating A.dimension r (F i))
    (alternating r).toNativeLinearTransport
  ordered_finite : ∀ r i, FiniteDimensional ℝ (NativeOrdered A.dimension r (F i))
  alternating_finite : ∀ r i, FiniteDimensional ℝ (NativeAlternating A.dimension r (F i))

def TensorData.ofNative (BL : NativeAdjointLaws A L F B) : TensorData A L F B where
  ordered := orderedData A F B
  alternating := alternatingData A F B
  ordered_prescribed _ := rfl
  alternating_prescribed _ := rfl
  ordered_laws := orderedLaws A L F B BL
  alternating_laws := alternatingLaws A L F B BL
  ordered_finite := ordered_finiteDimensional A F B
  alternating_finite := alternating_finiteDimensional A F B

namespace TensorData
variable {A L F B} (D : TensorData A L F B)

theorem ordered_slots (r : ℕ) (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeOrdered A.dimension r (F (A.sourceChart a))) (v : Fin r → A.Model) :
    (D.ordered r).overlap a x T (fun j => fderiv ℝ (A.arrow a) x (v j)) =
      B.transition a x (T v) := by
  rw [D.ordered_prescribed]
  exact ordered_true_slots A F B r a x hx T v

theorem alternating_slots (r : ℕ) (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeAlternating A.dimension r (F (A.sourceChart a))) (v : Fin r → A.Model) :
    (D.alternating r).overlap a x T (fun j => fderiv ℝ (A.arrow a) x (v j)) =
      B.transition a x (T v) := by
  rw [D.alternating_prescribed]
  exact alternating_true_slots A F B r a x hx T v

theorem ordered_metric (r s : ℕ) (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeOrdered A.dimension r (F (A.sourceChart a)))
    (U : NativeOrdered A.dimension s (F (A.sourceChart a)))
    (v : Fin r → A.Model) (w : Fin s → A.Model) :
    inner ℝ ((D.ordered r).overlap a x T (fun j => fderiv ℝ (A.arrow a) x (v j)))
      ((D.ordered s).overlap a x U (fun j => fderiv ℝ (A.arrow a) x (w j))) =
      inner ℝ (T v) (U w) := by
  rw [D.ordered_slots r a x hx, D.ordered_slots s a x hx]
  exact B.transition_inner a x hx _ _

theorem alternating_metric (r s : ℕ) (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeAlternating A.dimension r (F (A.sourceChart a)))
    (U : NativeAlternating A.dimension s (F (A.sourceChart a)))
    (v : Fin r → A.Model) (w : Fin s → A.Model) :
    inner ℝ ((D.alternating r).overlap a x T (fun j => fderiv ℝ (A.arrow a) x (v j)))
      ((D.alternating s).overlap a x U (fun j => fderiv ℝ (A.arrow a) x (w j))) =
      inner ℝ (T v) (U w) := by
  rw [D.alternating_slots r a x hx, D.alternating_slots s a x hx]
  exact B.transition_inner a x hx _ _

theorem ordered_bracket (r s : ℕ) (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeOrdered A.dimension r (F (A.sourceChart a)))
    (U : NativeOrdered A.dimension s (F (A.sourceChart a)))
    (v : Fin r → A.Model) (w : Fin s → A.Model) :
    B.bracket (A.targetChart a)
      ((D.ordered r).overlap a x T (fun j => fderiv ℝ (A.arrow a) x (v j)))
      ((D.ordered s).overlap a x U (fun j => fderiv ℝ (A.arrow a) x (w j))) =
      B.transition a x (B.bracket (A.sourceChart a) (T v) (U w)) := by
  rw [D.ordered_slots r a x hx, D.ordered_slots s a x hx]
  exact (B.transition_bracket a x hx _ _).symm

theorem alternating_bracket (r s : ℕ) (a : A.Arrow) (x : A.Model) (hx : x ∈ A.arrowDomain a)
    (T : NativeAlternating A.dimension r (F (A.sourceChart a)))
    (U : NativeAlternating A.dimension s (F (A.sourceChart a)))
    (v : Fin r → A.Model) (w : Fin s → A.Model) :
    B.bracket (A.targetChart a)
      ((D.alternating r).overlap a x T (fun j => fderiv ℝ (A.arrow a) x (v j)))
      ((D.alternating s).overlap a x U (fun j => fderiv ℝ (A.arrow a) x (w j))) =
      B.transition a x (B.bracket (A.sourceChart a) (T v) (U w)) := by
  rw [D.alternating_slots r a x hx, D.alternating_slots s a x hx]
  exact (B.transition_bracket a x hx _ _).symm
end TensorData
#print axioms TensorData.ofNative
end KnotHolonomy.ContractRevision20261117.SourceForward0306.GG29Construction
