#include "tinyxml2.h"
using namespace tinyxml2;
int main() {
    XMLDocument d;
    if (d.Parse("<?xml version=\"1.0\"?><items><!--demo--><item id=\"1\">sample</item></items>") != XML_SUCCESS)
        return 1;
    XMLPrinter out;
    if (!d.Accept(&out)) return 2;
    XMLDocument copy;
    d.DeepCopy(&copy);
    return copy.RootElement() == nullptr;
}
