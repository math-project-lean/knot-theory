import KnotHolonomy.ContractRevision20261117.SourceForward0306.Common.CommonSchema0
import LocalPair

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false

namespace Knot036.Tail
open Set Filter MeasureTheory Topology
open scoped Topology
open Knot036.Chart
open KnotHolonomy.ContractRevision20261117.SourceForward0306

theorem subseq_chart {d : ℕ} {J : Type*} {H : Type*}
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (U : Set (NativeE d)) (R : H →L[ℝ] Lp Fibre 2 (volume.restrict U))
    (a : J → H) (f : J → NativeE d → Fibre)
    (hr : ∀ j, (R (a j) : NativeE d → Fibre) =ᵐ[volume.restrict U] f j)
    (u : ℕ → J) (x : H) (hx : Tendsto (fun n => a (u n)) atTop (𝓝 x))
    (g : NativeE d → Fibre) (hg : (R x : NativeE d → Fibre) =ᵐ[volume.restrict U] g) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ᵐ z ∂(volume.restrict U), Tendsto (fun n => f (u (φ n)) z) atTop (𝓝 (g z)) := by
  have hNorm : Tendsto (fun n => R (a (u n))) atTop (𝓝 (R x)) :=
    (R.continuous.tendsto x).comp hx
  obtain ⟨φ, hφ, hPoint⟩ := (tendstoInMeasure_of_tendsto_Lp hNorm).exists_seq_tendsto_ae
  have hCoe : ∀ᵐ z ∂(volume.restrict U), ∀ n : ℕ,
      (R (a (u (φ n))) : NativeE d → Fibre) z = f (u (φ n)) z :=
    ae_all_iff.mpr (fun n => hr (u (φ n)))
  refine ⟨φ, hφ, ?_⟩
  filter_upwards [hPoint, hCoe, hg] with z hz hcz hgz
  have hSeq : (fun n => (R (a (u (φ n))) : NativeE d → Fibre) z) =
      (fun n => f (u (φ n)) z) := funext hcz
  change Tendsto (fun n => (R (a (u (φ n))) : NativeE d → Fibre) z) atTop
    (𝓝 ((R x : NativeE d → Fibre) z)) at hz
  rw [hSeq, hgz] at hz
  exact hz

#print axioms subseq_chart

end Knot036.Tail
end
