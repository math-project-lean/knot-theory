import KnotHolonomy.ProofExecution20261113.S4FundamentalUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryColumns
import KnotHolonomy.ProofExecution20261113.S4LocalTwistedCharts
import KnotHolonomy.ProofExecution20261113.S4TwistedComplexVectorBundle
import KnotHolonomy.ProofExecution20261113.S4TwistedTensorPrebundleFactory
import KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option debug.skipKernelTC false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

attribute [local instance]
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeH4InnerProductSpace
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusNormedSpaceReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusIsScalarTowerRealComplex
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafePlusSMulCommClassComplexReal
  KnotHolonomy.ProofExecution20261113.S4TwistedCliffordSmooth.importSafeMinusSMulCommClassComplexReal

namespace KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth

open Set Bundle Manifold Module
open KnotHolonomy.FullContracts20261013 KnotHolonomy.ProofExecution20261113
open S4StereographicMetric S4LocalTwistedCharts S4TwistedTensorPrebundleFactory
open scoped BigOperators Manifold ContDiff TensorProduct InnerProductSpace Matrix

universe u

private abbrev Column := Fin 2 × Fin 2
private abbrev UnitModel := EuclideanSpace ℂ Column

private def recordBoundary (stage : String) : IO Unit := do
  let stamp ← IO.monoMsNow
  let message := s!"B231:{stage}:NOT_PASS {stamp}"
  let cwd ← IO.Process.getCurrentDir
  if cwd.fileName == some "s" then
    IO.FS.withFile ".lake/build/log_e796bc6db7a7_B231_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  else if (cwd.parent.bind (fun p => p.fileName)) == some "B231" then
    IO.FS.withFile "B231_RESIDENT_BOUNDARIES.log" .append fun out => do
      out.putStrLn message
      out.flush
  let out ← IO.getStderr
  out.putStrLn message
  out.flush

run_cmd recordBoundary "BEGIN"

private def tensorBasis : OrthonormalBasis Column ℂ TensorModel :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).tensorProduct (EuclideanSpace.basisFun (Fin 2) ℂ)

private def unitCoordinate (i : Column) : UnitModel →L[ℂ] ℂ :=
  PiLp.proj 2 (fun _ : Column => ℂ) i

private def tensorCoordinate (i : Column) : TensorModel →L[ℂ] ℂ :=
  (unitCoordinate i).comp tensorBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap

local instance : ContMDiffMul 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiff_mul := by
    have h : ContMDiff (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℂ) ∞
        (@id (ℂ × ℂ)) := by
      rw [contMDiff_prod_module_iff, ← contMDiff_prod_iff]
      exact contMDiff_id
    exact (show ContDiff ℝ ∞ (fun p : ℂ × ℂ => p.1 * p.2) from contDiff_mul).contMDiff.comp h

local instance : ContMDiffInv₀ 𝓘(ℝ, ℂ) ∞ ℂ where
  contMDiffAt_inv₀ _x hx := (contDiffAt_inv ℝ hx).contMDiffAt

private theorem determinant_smooth {U : Set S4} {A : S4 → Matrix Column Column ℂ}
    (h : ∀ i j, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => A p i j) U) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => (A p).det) U := by
  simp_rw [Matrix.det_apply']
  apply contMDiffOn_finsetSum
  intro σ _
  exact contMDiffOn_const.mul (contMDiffOn_finsetProd fun i _ => h (σ i) i)

private theorem inverse_entries_smooth {U : Set S4} {A : S4 → Matrix Column Column ℂ}
    (h : ∀ i j, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => A p i j) U)
    (hDet : ∀ p ∈ U, (A p).det ≠ 0) :
    ∀ i j, ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => (A p)⁻¹ i j) U := by
  intro i j
  have hAdj : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => (A p).adjugate i j) U := by
    simp only [Matrix.adjugate_apply]
    apply determinant_smooth
    intro k l
    by_cases hk : k = j
    · subst k
      simp only [Matrix.updateRow_self]
      exact contMDiffOn_const
    · simpa only [Matrix.updateRow_ne hk] using h k l
  apply (((determinant_smooth h).inv₀ hDet).mul hAdj).congr
  intro p _
  simp only [Matrix.inv_def, Matrix.smul_apply, Ring.inverse_eq_inv, smul_eq_mul, Pi.mul_apply]

private theorem mulVec_smooth
    {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
    {I : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M] {U : Set M}
    {A : M → Matrix Column Column ℂ} {v : M → Column → ℂ}
    (hA : ∀ i j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun p => A p i j) U)
    (hv : ∀ j, ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun p => v p j) U) :
    ContMDiffOn I 𝓘(ℝ, UnitModel) ∞ (fun p => WithLp.toLp 2 (A p *ᵥ v p)) U := by
  have h : ContMDiffOn I 𝓘(ℝ, Column → ℂ) ∞ (fun p => A p *ᵥ v p) U := by
    apply contMDiffOn_pi_space.mpr
    intro i
    simp only [Matrix.mulVec, dotProduct]
    exact contMDiffOn_finsetSum fun j _ => (hA i j).mul (hv j)
  let pack := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Column => ℂ)).symm
  exact pack.toContinuousLinearMap.contDiff.contMDiff.comp_contMDiffOn h

run_cmd recordBoundary "FINITE_MATRIX_SMOOTH_END"

private theorem original_chart_unitary_coordinates
    {V : S4 → Type u} [∀ p, NormedAddCommGroup (V p)] [∀ p, InnerProductSpace ℂ (V p)]
    [∀ p, NormedSpace ℝ (V p)] [TopologicalSpace (Bundle.TotalSpace TensorModel V)]
    [FiberBundle TensorModel V] [VectorBundle ℝ TensorModel V]
    [ContMDiffVectorBundle ∞ TensorModel V (𝓡 4)]
    (e : Bundle.Trivialization TensorModel
      (Bundle.TotalSpace.proj : Bundle.TotalSpace TensorModel V → S4))
    [MemTrivializationAtlas e] [e.IsLinear ℂ]
    (c : Column → (p : S4) → V p)
    (hSmooth : ∀ j, ContMDiffOn (𝓡 4) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun p => Bundle.TotalSpace.mk' TensorModel p (c j p)) e.baseSet)
    (hBasis : ∀ p ∈ e.baseSet, Orthonormal ℂ (fun j => c j p) ∧
      ∀ z : V p, (∑ j : Column, inner ℂ (c j p) z • c j p) = z) :
    (ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, UnitModel) ∞
      (fun q : Bundle.TotalSpace TensorModel V =>
        WithLp.toLp 2 (fun j : Column => inner ℂ (c j q.proj) q.snd))
      (Bundle.TotalSpace.proj ⁻¹' e.baseSet)) ∧
    (ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, UnitModel)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × UnitModel => Bundle.TotalSpace.mk' TensorModel y.1
        (∑ j : Column, y.2 j • c j y.1)) (e.baseSet ×ˢ (Set.univ : Set UnitModel))) := by
  classical
  -- The columns are expressed in the original bundle chart and one fixed tensor basis.
  let A (p : S4) : Matrix Column Column ℂ :=
    fun i j => tensorCoordinate i (e (Bundle.TotalSpace.mk' TensorModel p (c j p))).2
  have hA (i j : Column) : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun p => A p i j) e.baseSet :=
    ((tensorCoordinate i).restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn
      ((e.contMDiffOn_section_baseSet_iff (IB := 𝓡 4)).mp (hSmooth j))
  have hDet (p : S4) (hp : p ∈ e.baseSet) : (A p).det ≠ 0 := by
    obtain ⟨hOrtho, hRepr⟩ := hBasis p hp
    have hSpan : ⊤ ≤ Submodule.span ℂ (Set.range (fun j => c j p)) := by
      intro z _
      rw [← hRepr z]
      exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩))
    let d : Basis Column ℂ (V p) := Basis.mk hOrtho.linearIndependent hSpan
    have hd : (⇑d : Column → V p) = fun j => c j p := Basis.coe_mk _ _
    let f := e.continuousLinearEquivAt ℂ p hp
    let dModel := d.map f.toLinearEquiv
    have hMatrix : A p = tensorBasis.toBasis.toMatrix dModel := by
      ext i j
      rw [Basis.toMatrix_apply, tensorBasis.coe_toBasis_repr_apply]
      change _ = tensorBasis.repr (f (d j)) i
      rw [congrFun hd j]
      rfl
    rw [hMatrix]
    exact Matrix.det_ne_zero_of_right_inverse (Basis.toMatrix_mul_toMatrix_flip tensorBasis.toBasis dModel)
  have hAction (p : S4) (hp : p ∈ e.baseSet) (v : Column → ℂ) :
      A p *ᵥ v = fun i =>
        tensorCoordinate i (e (Bundle.TotalSpace.mk' TensorModel p (∑ j : Column, v j • c j p))).2 := by
    let f := e.continuousLinearEquivAt ℂ p hp
    funext i
    change (∑ j : Column, A p i j * v j) = tensorCoordinate i (f (∑ j : Column, v j • c j p))
    simp only [map_sum, map_smul, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    change A p i j * v j = v j * A p i j
    exact mul_comm _ _
  constructor
  · rw [← e.source_eq]
    have hProj : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) (𝓡 4) ∞
        (Bundle.TotalSpace.proj : Bundle.TotalSpace TensorModel V → S4) e.source :=
      Bundle.contMDiffOn_proj V
    have hIn : MapsTo (Bundle.TotalSpace.proj : Bundle.TotalSpace TensorModel V → S4)
        e.source e.baseSet := fun _ hx => e.mem_source.mp hx
    have hSnd : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, TensorModel) ∞
        Prod.snd (Set.univ : Set (S4 × TensorModel)) := contMDiffOn_snd
    have hRaw : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, TensorModel) ∞
        (fun q => (e q).2) e.source :=
      hSnd.comp (e.contMDiffOn (IB := 𝓡 4) (n := ∞)) (mapsTo_univ _ _)
    have hMatrix (i j : Column) :=
      ((inverse_entries_smooth hA hDet i j).comp hProj hIn)
    have hVector (j : Column) :=
      ((tensorCoordinate j).restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn hRaw
    apply (mulVec_smooth (A := fun q : Bundle.TotalSpace TensorModel V => (A q.proj)⁻¹)
      (v := fun q i => tensorCoordinate i (e q).2) hMatrix hVector).congr
    rintro ⟨p, z⟩ hq
    have hp : p ∈ e.baseSet := e.mem_source.mp hq
    let v : Column → ℂ := fun j => inner ℂ (c j p) z
    have hAct := hAction p hp v
    rw [(hBasis p hp).2 z] at hAct
    change WithLp.toLp 2 v =
      WithLp.toLp 2 ((A p)⁻¹ *ᵥ fun i => tensorCoordinate i
        (e (Bundle.TotalSpace.mk' TensorModel p z)).2)
    rw [← hAct, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hDet p hp)),
      Matrix.one_mulVec]
  · let W := e.baseSet ×ˢ (Set.univ : Set UnitModel)
    let f := fun y : S4 × UnitModel =>
      Bundle.TotalSpace.mk' TensorModel y.1 (∑ j : Column, y.2 j • c j y.1)
    have hIn : MapsTo f W e.source := fun _ hy => e.mem_source.mpr hy.1
    have hX : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, UnitModel)) (𝓡 4) ∞ Prod.fst W :=
      contMDiffOn_fst
    have hY : ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, UnitModel)) 𝓘(ℝ, UnitModel) ∞ Prod.snd W :=
      contMDiffOn_snd
    have hMatrix (i j : Column) := (hA i j).comp hX (fun _ hy => hy.1)
    have hVector (j : Column) :=
      ((unitCoordinate j).restrictScalars ℝ).contDiff.contMDiff.comp_contMDiffOn hY
    let unpack := tensorBasis.repr.symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
    have hSmooth := unpack.contDiff.contMDiff.comp_contMDiffOn
      (mulVec_smooth (A := fun y : S4 × UnitModel => A y.1)
        (v := fun y i => y.2 i) hMatrix hVector)
    apply (e.contMDiffOn_iff (IB := 𝓡 4) hIn).mpr
    refine ⟨hX, hSmooth.congr ?_⟩
    intro y hy
    have hAct := congrArg (WithLp.toLp 2) (hAction y.1 hy.1 (fun j => y.2 j))
    change WithLp.toLp 2 (A y.1 *ᵥ fun j => y.2 j) = tensorBasis.repr (e (f y)).2 at hAct
    change (e (f y)).2 = tensorBasis.repr.symm (WithLp.toLp 2 (A y.1 *ᵥ fun j => y.2 j))
    rw [hAct, LinearIsometryEquiv.symm_apply_apply]

run_cmd recordBoundary "ORIGINAL_CHART_COORDINATES_END"


set_option linter.style.haveILetI false in
theorem twistedPlus_unitary_coordinate_smooth :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4),
    let U := S4LocalTwistedCharts.plusBase E a b;
    let e := S4LocalTwistedCharts.plusChart a;
    let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
    let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
    (ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
      (fun q : Bundle.TotalSpace TensorModel (TwistedPlus E) =>
        WithLp.toLp 2 (fun ij : Fin 2 × Fin 2 => inner ℂ (c ij q.proj) q.snd))
      (Bundle.TotalSpace.proj ⁻¹' U)) ∧
    (ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel (E := TwistedPlus E) y.1
        (∑ ij : Fin 2 × Fin 2, y.2 ij • c ij y.1)) (U ×ˢ (Set.univ : Set model))) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedPlus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).1
  intro a b
  have he : plusPretrivialization E a b ∈ (plusRealPrebundle E).pretrivializationAtlas := by
    rw [(plus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let t := (plusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas t := ⟨⟨_, he, rfl⟩⟩
  let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
    ((plusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p)
  have h := S4TwistedUnitaryColumns.twistedPlus_unitary_columns E a b
  exact original_chart_unitary_coordinates t c h.1 (fun p hp =>
    ⟨(h.2 p hp).1, fun z => ((h.2 p hp).2 z).1⟩)

run_cmd recordBoundary "PLUS_COORDINATES_END"


set_option linter.style.haveILetI false in
theorem twistedMinus_unitary_coordinate_smooth :
    ∀ (E : ASDSectors.NativeSU2Bundle.{u} S4),
    letI := (plusRealPrebundle E).totalSpaceTopology;
    letI := (minusRealPrebundle E).totalSpaceTopology;
    letI := (plusRealPrebundle E).toFiberBundle;
    letI := (minusRealPrebundle E).toFiberBundle;
    letI := (plusRealPrebundle E).toVectorBundle;
    letI := (minusRealPrebundle E).toVectorBundle;
    letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E;
    letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E;
    ∀ (a b : S4),
    let U := S4LocalTwistedCharts.minusBase E a b;
    let e := S4LocalTwistedCharts.minusChart a;
    let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
      (e.symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
        (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p);
    let model := EuclideanSpace ℂ (Fin 2 × Fin 2);
    (ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, TensorModel)) 𝓘(ℝ, model) ∞
      (fun q : Bundle.TotalSpace TensorModel (TwistedMinus E) =>
        WithLp.toLp 2 (fun ij : Fin 2 × Fin 2 => inner ℂ (c ij q.proj) q.snd))
      (Bundle.TotalSpace.proj ⁻¹' U)) ∧
    (ContMDiffOn ((𝓡 4).prod 𝓘(ℝ, model)) ((𝓡 4).prod 𝓘(ℝ, TensorModel)) ∞
      (fun y : S4 × model => Bundle.TotalSpace.mk' TensorModel (E := TwistedMinus E) y.1
        (∑ ij : Fin 2 × Fin 2, y.2 ij • c ij y.1)) (U ×ˢ (Set.univ : Set model))) := by
  intro E
  letI := (plusRealPrebundle E).totalSpaceTopology
  letI := (minusRealPrebundle E).totalSpaceTopology
  letI := (plusRealPrebundle E).toFiberBundle
  letI := (minusRealPrebundle E).toFiberBundle
  letI := (plusRealPrebundle E).toVectorBundle
  letI := (minusRealPrebundle E).toVectorBundle
  letI := S4TwistedComplexVectorBundle.plusComplexVectorBundle E
  letI := S4TwistedComplexVectorBundle.minusComplexVectorBundle E
  letI : ContMDiffVectorBundle ∞ TensorModel (TwistedMinus E) (𝓡 4) :=
    (S4TwistedCliffordSmooth.twisted_bundle_smooth E).2
  intro a b
  have he : minusPretrivialization E a b ∈ (minusRealPrebundle E).pretrivializationAtlas := by
    rw [(minus_realPrebundle_values E).1]
    exact ⟨(a, b), rfl⟩
  let t := (minusRealPrebundle E).trivializationOfMemPretrivializationAtlas he
  letI : MemTrivializationAtlas t := ⟨⟨_, he, rfl⟩⟩
  let c := fun (ij : Fin 2 × Fin 2) (p : S4) =>
    ((minusChart a).symmL ℂ p (EuclideanSpace.basisFun (Fin 2) ℂ ij.1)) ⊗ₜ[ℂ]
      (S4FundamentalUnitaryColumns.fundamentalUnitaryColumns E b ij.2 p)
  have h := S4TwistedUnitaryColumns.twistedMinus_unitary_columns E a b
  exact original_chart_unitary_coordinates t c h.1 (fun p hp =>
    ⟨(h.2 p hp).1, fun z => ((h.2 p hp).2 z).1⟩)

run_cmd recordBoundary "MINUS_COORDINATES_END"

run_cmd recordBoundary "SOURCE_EOF"

end KnotHolonomy.ProofExecution20261113.S4TwistedUnitaryCoordinateSmooth
