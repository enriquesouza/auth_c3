import AuthSpec.Emit
import AuthSpec.Base64AndCompare
import AuthSpec.PasswordEnvelope
import AuthSpec.TokenText
namespace AuthSpec
def allGenerated : List (String × String) :=
  AuthSpec.Base64AndCompare.generated ++
  AuthSpec.PasswordEnvelope.generated ++
  AuthSpec.TokenText.generated
end AuthSpec
