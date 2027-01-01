import KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature

/-!
The actual native covariant derivative of the literal original normal residue
i(2P-Id). The original parallel projection and original SU2 complex Leibniz
law are used, with genuine local section germs. No derivative of the residue
is supplied as an assumption, and no global bundle splitting is introduced.
-/
noncomputable section
set_option autoImplicit false
set_option debug.skipKernelTC false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Bundle Manifold Topology
open scoped Topology Manifold ContDiff Bundle
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013 Completion ASDSectors ASDReference
open KnotHolonomy.ContractRevision20261025.NativeClosedSurfaceNeighborhood
open KnotHolonomy.ContractRevision20261027.NativeActualAmbientReferenceDeterminantNecessity
open KnotHolonomy.ContractRevision20261029.ActualParallelReductionCurvature

namespace KnotHolonomy.ContractRevision20261029.ActualParallelResidueDifferential
universe u
variable {K : Representative} {d : ImmersedDisk K}
    (G : Geometry d) (E : FramedSU2Bundle.{u} d G)

local instance actualAmbientFiberCharts :
    ChartedSpace (ModelProd (Model 4) SU2Model) (TotalSpace SU2Model E.AmbientFiber) := by
  letI := G.ambientCharts
  exact FiberBundle.chartedSpace (B := Ambient d) (HB := Model 4)
    (F := SU2Model) (E := E.AmbientFiber)

/-- Complex scalar multiplication is genuinely smooth in the original real
manifold bundle atlas, which is complex linear on the fibers. -/
theorem complex_smul_section_smoothOn (a : ℂ)
    (U : Set (Ambient d)) (s : (x : Ambient d) → E.AmbientFiber x)
    (hs : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model E.AmbientFiber)) U) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (TotalSpace.mk' SU2Model x (a • s x) : TotalSpace SU2Model E.AmbientFiber)) U := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  intro x hx
  rw [contMDiffWithinAt_section]
  let e := trivializationAt SU2Model E.AmbientFiber x
  have he : x ∈ e.baseSet := mem_baseSet_trivializationAt SU2Model E.AmbientFiber x
  have hsc := (contMDiffWithinAt_section.mp (hs x hx))
  let L : SU2Model →L[ℝ] SU2Model := (a • ContinuousLinearMap.id ℂ SU2Model).restrictScalars ℝ
  have hm : ContMDiffWithinAt (𝓡 4) 𝓘(ℝ, SU2Model) ∞
      (fun y => a • (e ⟨y, s y⟩).2) U x :=
    L.contMDiff.contMDiffAt.comp_contMDiffWithinAt x hsc
  apply hm.congr_of_eventuallyEq_of_mem _ hx
  filter_upwards [mem_nhdsWithin_of_mem_nhds (e.open_baseSet.mem_nhds he)] with y hy
  exact (e.linear ℂ hy).2 a (s y)

/-- The original global complex Leibniz law gives the local constant-scalar
law by actual smooth section globalization and native germ locality. -/
theorem covariant_complex_smul_local
    (B : AmbientConnection E) (hB : AmbientSU2Condition E B)
    (U : Set (Ambient d)) (hU : IsOpen U)
    (s : (x : Ambient d) → E.AmbientFiber x)
    (hs : letI := G.ambientCharts; letI := G.ambientManifold;
      ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
        (fun x => (TotalSpace.mk' SU2Model x (s x) : TotalSpace SU2Model E.AmbientFiber)) U)
    (x : Ambient d) (hx : x ∈ U) (a : ℂ)
    (v : letI := G.ambientCharts; TangentSpace (𝓡 4) x) :
    B (fun y => a • s y) x v = a • B s x v := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  letI := G.ambientT2
  letI := ambient_sigmaCompact G
  letI := ambient_normal G
  obtain ⟨t, ht, hts⟩ := actualSmoothSection_globalGerm E.bundle U hU x hx s hs
  have ha := complex_smul_section_smoothOn G E a U s hs
  have hat := complex_smul_section_smoothOn G E a Set.univ t ht.contMDiffOn
  have hsd := (hs.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have htd := ht.mdifferentiable (by simp) x
  have had := (ha.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hatd := (contMDiffOn_univ.mp hat).mdifferentiable (by simp) x
  have he := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq htd hsd Filter.univ_mem hts
  have hea := B.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hatd had Filter.univ_mem
    (hts.mono (fun y hy => congrArg (fun z => a • z) hy))
  rw [← congrArg (fun L => L v) hea, ← congrArg (fun L => L v) he]
  have h := hB.1 (fun _ => a) t contMDiff_const ht x v
  simpa only [mvfderiv_const, ContinuousLinearMap.zero_apply, zero_smul, add_zero] using h

variable (R : NormalReduction E)

/-- A total ambient section whose restriction to R.neighborhood is exactly
the original residueAction on the same actual section. -/
def residueSection (s : (x : Ambient d) → E.AmbientFiber x)
    (x : Ambient d) : E.AmbientFiber x :=
  Complex.I • ((2 : ℝ) • projectedSection E R s x + (-1 : ℝ) • s x)

theorem residueSection_apply (s : (x : Ambient d) → E.AmbientFiber x)
    (q : R.neighborhood) :
    residueSection G E R s q.val = residueAction E R q (s q.val) := by
  simp only [residueSection, projectedSection, dif_pos q.property, residueAction,
    two_smul, neg_one_smul, sub_eq_add_neg]

theorem residueSection_smoothOn (s : (x : Ambient d) → E.AmbientFiber x)
    (hs : SmoothAmbientSection E s) :
    letI := G.ambientCharts; letI := G.ambientManifold;
    ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, SU2Model)) ∞
      (fun x => (TotalSpace.mk' SU2Model x (residueSection G E R s x) :
        TotalSpace SU2Model E.AmbientFiber)) R.neighborhood := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  exact complex_smul_section_smoothOn G E Complex.I R.neighborhood _
    (((projectedSection_smoothOn G E R s hs).const_smul_section (a := (2 : ℝ))).add_section
      (hs.contMDiffOn.const_smul_section (a := (-1 : ℝ))))

/-- Actual covariant constancy of i(2P-Id), derived from ParallelReduction.
All original ambient tangent values and every original smooth section remain. -/
theorem residueSection_covariant
    (B : AmbientConnection E) (hB : AmbientSU2Condition E B)
    (hP : ParallelReduction E R B)
    (s : (x : Ambient d) → E.AmbientFiber x) (hs : SmoothAmbientSection E s)
    (q : R.neighborhood) (v : letI := G.ambientCharts; TangentSpace (𝓡 4) q.val) :
    B (residueSection G E R s) q.val v = residueAction E R q (B s q.val v) := by
  letI := G.ambientCharts
  letI := G.ambientManifold
  have hp := projectedSection_smoothOn G E R s hs
  have hpd := (hp.contMDiffAt (R.neighborhood.isOpen.mem_nhds q.property)).mdifferentiableAt (by simp)
  have hsd := hs.mdifferentiable (by simp) q.val
  have hsum := (hp.const_smul_section (a := (2 : ℝ))).add_section
    (hs.contMDiffOn.const_smul_section (a := (-1 : ℝ)))
  change B (fun y => Complex.I • ((2 : ℝ) • projectedSection E R s y +
    (-1 : ℝ) • s y)) q.val v = _
  erw [covariant_complex_smul_local G E B hB R.neighborhood
    R.neighborhood.isOpen _ hsum q.val q.property Complex.I v]
  have hadd := B.isCovariantDerivativeOnUniv.add
    (hpd.smul_const_section (a := (2 : ℝ))) (hsd.smul_const_section (a := (-1 : ℝ)))
  have h2 := B.isCovariantDerivativeOnUniv.smul_const (2 : ℝ) hpd
  have hm := B.isCovariantDerivativeOnUniv.smul_const (-1 : ℝ) hsd
  change Complex.I • (B ((2 : ℝ) • projectedSection E R s + (-1 : ℝ) • s) q.val v) = _
  erw [hadd, h2, hm]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, hP s hs q v,
    residueAction, two_smul, neg_one_smul, sub_eq_add_neg, ContinuousLinearMap.neg_apply]

#print axioms covariant_complex_smul_local
#print axioms residueSection_covariant
end KnotHolonomy.ContractRevision20261029.ActualParallelResidueDifferential
end
