import KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG18ConsumerGG19
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SphereHomologyVanishing
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
open KnotHolonomy.Unknotting.KnotType
open DifferentialGeometry.Topology

theorem originalS3_H1_subsingleton : Subsingleton (integralSingularHomology 1 S3) := by
  exact integralSphereHomology_subsingleton 3 1 _ (by simp) (by norm_num) (by norm_num)

theorem originalS3_H2_subsingleton : Subsingleton (integralSingularHomology 2 S3) := by
  exact integralSphereHomology_subsingleton 3 2 _ (by simp) (by norm_num) (by norm_num)

theorem originalCircle_H2_subsingleton : Subsingleton (integralSingularHomology 2 Circle) := by
  exact integralSphereHomology_subsingleton 1 2 ℂ (by simp) (by norm_num) (by norm_num)

end KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.originalS3_H1_subsingleton
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.originalS3_H2_subsingleton
#print axioms KnotHolonomy.ContractRevision20261117.SourceForward0306.Geometry.GG19.originalCircle_H2_subsingleton
