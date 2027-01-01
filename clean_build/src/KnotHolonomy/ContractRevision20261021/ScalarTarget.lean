import KnotHolonomy.ContractRevision20261021.DomainSubmodules
import KnotHolonomy.ContractRevision20261021.CoreApproximation

/-! The scalar component embeds isometrically in the exact original
scalar-plus-self-dual target closure. This uses genuine scalar core
approximations paired with the same zero self-dual core, and does not
replace the prescribed target by a product of maximal weak domains. -/
/-!
E21 UNVERIFIED SOURCE. These maps have the exact revised core-closure
carriers, actual physical operators, original whole-jet norms, and one
output for each input. Linearity uses proved zero-jet faithfulness, not
an independent witness for each algebra law. The scalar injection uses
one genuine scalar core sequence and the actual zero self-dual tensor.
All statements require exact-source native checking and a fresh audit.
-/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Bundle Manifold MeasureTheory Filter
open scoped Topology ContDiff Manifold

namespace KnotHolonomy.ContractRevision20261021.ScalarTarget
open KnotHolonomy.Dots.SharedGeometry KnotHolonomy.Unknotting.KnotType
open KnotHolonomy.ProofContracts20261013.ModuliFourGeometry
open KnotHolonomy.FullContracts20261013
open KnotHolonomy.ContractRevision20261021.CoreSubmodules
open KnotHolonomy.ContractRevision20261021.DomainSubmodules
open KnotHolonomy.ContractRevision20261020.NativeCovariantCalculus KnotHolonomy.ContractRevision20261021.CoreApproximation

universe u
variable {K : Representative} {d : ImmersedDisk K} {G : Completion.Geometry d}
  (E : ASDSectors.FramedSU2Bundle.{u} d G) (J : ASDAdjoint.Geometry E)
  {nu : ℕ} {omega : ℝ} (atlas : ASDAdjoint.OrbifoldAtlas E nu omega)
  (g : ASDGeometry.Metric G) (mu : ASDGeometry.VolumeMeasure G)
  (Aref : ASDConfiguration.SmoothSU2Connection E)
  (Dref : ASDAdjoint.NativeAdjointConnection E J Aref.val.val) (m : ℕ)

theorem originalScalarCore_in_targetCore
    (b : KnotHolonomy.ContractRevision20261021.ASDLinearization.ScalarCore E J atlas g mu Aref Dref m) :
    WithLp.toLp 2
      (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap E J atlas g mu Aref.val.val Dref 0 (m-1) b,
        (0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 2 (m-1))) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetCoreSet E J atlas g mu Aref Dref m := by
  letI := G.ambientCharts; letI := G.ambientManifold
  refine ⟨b,revisedOrbifoldCoreZero E atlas J g mu Aref.val.val Dref 2 (m-1),
    (0 : KnotHolonomy.ContractRevision20261021.ASDClosedGraph.TwoForm E),?_,?_⟩
  · rw [revisedJetMap_zero]
  · intro q
    exact ⟨rfl,nativeHodgeAt_zero G g q⟩

theorem originalScalar_in_target
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref.val.val Dref 0 (m-1)) :
    WithLp.toLp 2 (u.val,(0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 2 (m-1))) ∈
      KnotHolonomy.ContractRevision20261021.ASDLinearization.TargetSet E J atlas g mu Aref Dref m := by
  have hu := u.property
  change u.val ∈ closure (Set.range
    (KnotHolonomy.ContractRevision20261021.ASDDomains.jetMap
      E J atlas g mu Aref.val.val Dref 0 (m-1))) at hu
  obtain ⟨v,hv,hconv⟩ := mem_closure_iff_seq_limit.mp hu
  choose b hbval using hv
  have hb := hconv.congr (fun n => (hbval n).symm)
  have hi : Continuous (fun x : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 0 (m-1) =>
      WithLp.toLp 2 (x,(0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 2 (m-1)))) :=
    (WithLp.prod_continuous_toLp 2 _ _).comp (continuous_id.prodMk continuous_const)
  have ht := (hi.tendsto u.val).comp hb
  apply isClosed_closure.mem_of_tendsto ht
  exact Eventually.of_forall (fun n => subset_closure
    (originalScalarCore_in_targetCore E J atlas g mu Aref Dref m (b n)))

theorem originalScalar_in_target_norm
    (u : KnotHolonomy.ContractRevision20261021.ASDDomains.Sobolev E J atlas g mu Aref.val.val Dref 0 (m-1)) :
    ‖WithLp.toLp 2 (u.val,(0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 2 (m-1)))‖ = ‖u.val‖ :=
  WithLp.norm_toLp_fst 2 _ _ u.val

/-- Its domain and codomain carriers are the exact already fixed original
closures; the map is the literal scalar injection with zero second component. -/
def originalScalarTargetInjection :
    revisedSobolevSubmodule E atlas J g mu Aref.val.val Dref 0 (m-1) →L[ℝ]
      revisedTargetSubmodule E J atlas g mu Aref Dref m := by
  let f : revisedSobolevSubmodule E atlas J g mu Aref.val.val Dref 0 (m-1) →ₗ[ℝ]
      revisedTargetSubmodule E J atlas g mu Aref Dref m :=
    { toFun := fun u => ⟨WithLp.toLp 2 (u.val,(0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 2 (m-1))),
        originalScalar_in_target E J atlas g mu Aref Dref m u⟩
      map_add' := by
        intro u v
        apply Subtype.ext
        change WithLp.toLp 2 (u.val+v.val,(0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 2 (m-1))) =
          WithLp.toLp 2 (u.val,0)+WithLp.toLp 2 (v.val,0)
        apply WithLp.ofLp_injective 2
        simp only [WithLp.ofLp_toLp,WithLp.ofLp_add,Prod.mk_add_mk,add_zero]
      map_smul' := by
        intro c u
        apply Subtype.ext
        change WithLp.toLp 2 (c • u.val,(0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 2 (m-1))) =
          c • WithLp.toLp 2 (u.val,0)
        apply WithLp.ofLp_injective 2
        simp only [WithLp.ofLp_toLp,WithLp.ofLp_smul,Prod.smul_mk,smul_zero] }
  apply f.mkContinuous 1
  intro u
  change ‖WithLp.toLp 2 (u.val,(0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 2 (m-1)))‖ ≤ 1*‖u.val‖
  rw [WithLp.norm_toLp_fst,one_mul]

theorem originalScalarTargetInjection_value
    (u : revisedSobolevSubmodule E atlas J g mu Aref.val.val Dref 0 (m-1)) :
    (originalScalarTargetInjection E J atlas g mu Aref Dref m u).val =
      WithLp.toLp 2 (u.val,(0 : KnotHolonomy.ContractRevision20261021.ASDDomains.JetSpace mu 2 (m-1))) := rfl

#print axioms originalScalar_in_target
#print axioms originalScalarTargetInjection

end KnotHolonomy.ContractRevision20261021.ScalarTarget
