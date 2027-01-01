import P026TruthAuditSectionMatrix
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection

/-! Actual unitary columns on the nonzero locus, extended by zero only as
set-theoretic sections. A cutoff supported inside that locus gives a genuinely
globally smooth section of the original bundle. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Manifold Bundle
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
open KnotHolonomy.FullContracts20261013 ASDSectors ASDAdjoint
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.ContractRevision20261026
open NativeActualSectionUnitaryFrame NativeActualSectionUnitaryFrameRegularity

universe u
variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 4) M]
  [IsManifold (𝓡 4) ∞ M] (B : NativeSU2Bundle.{u} M)
  (σ : ∀ q, B.Fiber q)
  (hσ : ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
    (fun q => (⟨q, σ q⟩ : TotalSpace SU2Model B.Fiber)))

def partialUnitaryColumn (v : SU2Model) (q : M) : B.Fiber q := by
  classical
  exact if hq : q ∈ sectionNonzeroOpen B σ hσ then
    sectionUnitaryFrame B σ hσ ⟨q, hq⟩ v else 0

theorem partialUnitaryColumn_on (v : SU2Model)
    (q : sectionNonzeroOpen B σ hσ) :
    partialUnitaryColumn B σ hσ v q.val = sectionUnitaryFrame B σ hσ q v := by
  simp [partialUnitaryColumn, q.property]

variable [T2Space M] [NormalSpace M] [SigmaCompactSpace M]

theorem partialUnitaryColumn_contMDiffAt (v : SU2Model)
    (q : sectionNonzeroOpen B σ hσ) :
    ContMDiffAt (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p => (⟨p, partialUnitaryColumn B σ hσ v p⟩ : TotalSpace SU2Model B.Fiber))
      q.val := by
  let e := trivializationAt SU2Model B.Fiber q.val
  have hq : q.val ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model B.Fiber q.val
  rw [e.contMDiffAt_section_iff hq]
  apply (contMDiffAt_subtype_iff (U := sectionNonzeroOpen B σ hσ) (x := q)).mp
  have hv := (sectionMatrix_inverse_smooth B σ hσ e q hq).clm_apply
    (contMDiffAt_const (c := v))
  apply hv.congr_of_eventuallyEq
  have hnear : ∀ᶠ p in 𝓝 q, p.val ∈ e.baseSet :=
    continuous_subtype_val.continuousAt (e.open_baseSet.mem_nhds hq)
  filter_upwards [hnear] with p hp
  rw [partialUnitaryColumn_on]
  exact (sectionMatrix_inverse_apply B σ hσ e p hp v).symm

theorem partialUnitaryColumn_contMDiffOn (v : SU2Model) :
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p => (⟨p, partialUnitaryColumn B σ hσ v p⟩ : TotalSpace SU2Model B.Fiber))
      (sectionNonzeroOpen B σ hσ) := by
  intro q hq
  exact (partialUnitaryColumn_contMDiffAt B σ hσ v ⟨q, hq⟩).contMDiffWithinAt

theorem cutoffUnitaryColumn_contMDiff (v : SU2Model) (φ : M → ℝ)
    (hφ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ φ)
    (hsupp : tsupport φ ⊆ (sectionNonzeroOpen B σ hσ : Set M)) :
    ContMDiff (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun p => (⟨p, φ p • partialUnitaryColumn B σ hσ v p⟩ :
        TotalSpace SU2Model B.Fiber)) := by
  exact ContMDiffOn.smul_section_of_tsupport hφ.contMDiffOn
    (sectionNonzeroOpen B σ hσ).isOpen hsupp (partialUnitaryColumn_contMDiffOn B σ hσ v)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.P026Ordinary
