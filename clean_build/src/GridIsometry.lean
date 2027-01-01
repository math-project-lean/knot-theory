import FrameEmbedding
import CutRows
import RowSum
noncomputable section
namespace Knot036.Chart
open Set Function Filter Topology MeasureTheory
open scoped Topology ContDiff BigOperators
open KnotHolonomy.ContractRevision20261117.SourceForward0306
set_option autoImplicit false
set_option quotPrecheck false
set_option debug.skipKernelTC false
set_option Elab.async false
set_option maxHeartbeats 1730000
set_option maxRecDepth 9200

variable {M : Type*} [TopologicalSpace M] [MeasurableSpace M] [BorelSpace M]
  [T2Space M] [CompactSpace M] (A : NativeAtlasData M)
  {H σ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [AddCommGroup σ] [Module ℝ σ]

abbrev Point := (Label A × Fin 12) × A.Model
def area : Measure (Point A) := rowMeasure (Label A) (volume : Measure A.Model)

local notation "E" => EuclideanSpace ℝ (Fin 12)
def values (v : A.Chart → σ → A.Model → E) (s : σ) : Point A → ℝ :=
  rowValue (fun a : Label A => cut A a (v (patch A a) s))

theorem values_at (v : A.Chart → σ → A.Model → E) (s : σ) (a : Label A)
    (k : Fin 12) (z : A.Model) :
    values A v s ((a,k),z) = factor A a z * v (patch A a) s z k := rfl

theorem grid_isometry (L : NativeAtlasLaws A)
    (u : σ →ₗ[ℝ] H) (hu : DenseRange u)
    (v : A.Chart → σ → A.Model → E)
    (hv : ∀ i s, ContDiffOn ℝ ∞ (v i s) (A.domain i))
    (hlin : ∀ i s t (c : ℝ) z, v i (s + c • t) z = v i s z + c • v i t z)
    (g : A.Chart → σ → A.Model → ℝ)
    (hg : ∀ i s z, z ∈ A.domain i → ‖v i s z‖ ^ 2 = g i s z)
    (hi : ∀ s, (∑ a : Label A, ∫ z in A.domain (patch A a),
      factor A a z ^ 2 * g (patch A a) s z) = ‖u s‖ ^ 2) :
    ∃ j : H →ₗᵢ[ℝ] Lp ℝ 2 (area A), ∀ s, (fun p => (j (u s)) p) =ᵐ[area A] values A v s := by
  let w (s : σ) (a : Label A) := cut A a (v (patch A a) s)
  have hm (s : σ) (a : Label A) : MemLp (w s a) 2 volume :=
    cut_mem A L a _ (hv _ s)
  have h (s : σ) := row_sum (volume : Measure A.Model) (w s) (hm s)
  refine frame_embedding (area A) u hu (values A v) (fun s => (h s).1) ?_ ?_
  · rintro s t c ⟨⟨a,i⟩,z⟩
    rw [values_at,values_at,values_at,hlin]
    change factor A a z * (v (patch A a) s z i + c * v (patch A a) t z i) =
      factor A a z * v (patch A a) s z i + c * (factor A a z * v (patch A a) t z i)
    ring
  · intro s
    refine (h s).2.trans (Eq.trans ?_ (hi s))
    apply Finset.sum_congr rfl
    intro a _
    exact cut_norm A a (v (patch A a) s) _ (hg _ s)

#print axioms Point
#print axioms area
#print axioms values
#print axioms values_at
#print axioms grid_isometry
end Knot036.Chart
end
