import KnotHolonomy.Dots.Development.ImmersedCobordism.GlobalSiteLineHermitian

/-! # Actual fiber comparison in every gluing chart -/
noncomputable section
open Set Function Filter Bundle Manifold
open scoped Topology ComplexConjugate ContDiff Manifold
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.Dots.Development.ImmersedCobordism
open KnotHolonomy.Dots.SharedGeometry
attribute [local instance] Classical.propDecidable

theorem globalSiteLineFiberToLocal_chart (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y)
    (hi : q ∈ globalSiteLineBaseSet d y i) (v : GlobalSiteLineFiber d y q) :
    globalSiteLineFiberToLocal d y q hq v =
      ((globalSiteLineTrivialization d y i) ⟨q,v⟩).2 • globalSiteLineFrame d y i q := by
  let j := (globalSiteLineCore d y).indexAt q
  have hj : q ∈ globalSiteLineBaseSet d y j := (globalSiteLineCore d y).mem_baseSet_at q
  have hrec := tautological_unit_reconstruct (localBlowupSphere (globalFormSiteInverse d y q))
    (globalSiteLineFrame d y i q) (globalSiteLineFrame_unit d y i q hq hi) (globalSiteLineFrame d y j q)
  rw [← globalSiteLineTransitionCoefficient_local d y j i q hq hj hi] at hrec
  rw [globalSiteLineFiberToLocal_apply]
  change (globalSiteLineRawCoordinate d y q v) • globalSiteLineFrame d y j q =
    (globalSiteLineTransitionCoefficient d y j i q * (globalSiteLineRawCoordinate d y q v)) • globalSiteLineFrame d y i q
  rw [mul_comm, ← smul_smul, hrec]

theorem globalSiteLineFiberToLocal_hermitian (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (q : GlobalBlowup d) (hq : q ∈ globalLocalSiteImage d y) (v w : GlobalSiteLineFiber d y q) :
    physicalHermitian (globalSiteLineFiberToLocal d y q hq v).val
      (globalSiteLineFiberToLocal d y q hq w).val = globalSiteLineHermitian d y q v w := by
  rw [globalSiteLineFiberToLocal_apply, globalSiteLineFiberToLocal_apply]
  change physicalHermitian ((globalSiteLineRawCoordinate d y q v) • (globalSiteLineFrame d y ((globalSiteLineCore d y).indexAt q) q).val)
    ((globalSiteLineRawCoordinate d y q w) • (globalSiteLineFrame d y ((globalSiteLineCore d y).indexAt q) q).val) = _
  rw [physicalHermitian_smul_left, physicalHermitian_smul_right,
    globalSiteLineFrame_unit d y _ q hq ((globalSiteLineCore d y).mem_baseSet_at q), mul_one]
  rfl

def globalSiteLineLocalValue (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : GlobalSiteLineTotal d y) : ℂ × ℂ :=
  if hq : p.proj ∈ globalLocalSiteImage d y then (globalSiteLineFiberToLocal d y p.proj hq p.snd).val else 0

theorem globalSiteLineLocalValue_chart (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (i : Option Bool) (p : GlobalSiteLineTotal d y) (hq : p.proj ∈ globalLocalSiteImage d y)
    (hi : p.proj ∈ globalSiteLineBaseSet d y i) :
    globalSiteLineLocalValue d y p =
      ((globalSiteLineTrivialization d y i) p).2 • (globalSiteLineFrame d y i p.proj).val := by
  rw [globalSiteLineLocalValue, dite_eq_left hq, globalSiteLineFiberToLocal_chart d y i p.proj hq hi p.snd]
  rfl

theorem globalSiteLineLocalValue_smoothAt (d : ImmersedDisk K) (y : ActualDoublePoint d)
    (p : GlobalSiteLineTotal d y) (hp : p.proj ∈ globalLocalSiteImage d y) :
    ContMDiffAt ((𝓡∂ 4).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞ (globalSiteLineLocalValue d y) p := by
  let i := (globalSiteLineCore d y).indexAt p.proj
  have hi : p.proj ∈ globalSiteLineBaseSet d y i := (globalSiteLineCore d y).mem_baseSet_at p.proj
  have hbase := Bundle.contMDiff_proj (F := ℂ) (IB := 𝓡∂ 4) (n := ∞) (GlobalSiteLineFiber d y)
  have htriv := ((globalSiteLineTrivialization d y i).contMDiffOn (IB := 𝓡∂ 4) (n := ∞)).contMDiffAt
    ((globalSiteLineTrivialization d y i).open_source.mem_nhds hi)
  have hframe := (globalSiteLineFrame_value_smoothAt d y i p.proj hp hi).comp p (hbase p)
  have hmul := ((ContinuousLinearMap.lsmul ℝ ℂ : ℂ →L[ℝ] (ℂ × ℂ) →L[ℝ] (ℂ × ℂ)).contDiff.contMDiff.contMDiffAt.comp
    p htriv.snd).clm_apply hframe
  apply hmul.congr_of_eventuallyEq
  filter_upwards [((globalSiteLineBaseSet_isOpen d y i).preimage hbase.continuous).mem_nhds hi,
    ((globalLocalSiteImage d y).isOpen.preimage hbase.continuous).mem_nhds hp] with q hqi hq
  exact globalSiteLineLocalValue_chart d y i q hq hqi

end KnotHolonomy.Dots.Development.ImmersedCobordism
